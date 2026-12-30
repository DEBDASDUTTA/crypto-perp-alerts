import argparse
import base64
import csv
import gzip
import json
import os
import smtplib
import time
from email.message import EmailMessage
import urllib.error
import urllib.parse
import urllib.request
from datetime import datetime, timedelta, timezone

# ================= CONFIGURATION (v4.3 — CE CHAMPION + QUALITY-ONLY PE) =================
TOP_N_LIQUID_MOVERS     = 0       # 0 = scan ALL active F&O stocks (no top-N cap)
MIN_ABS_MOVE_PCT        = 0.8     # Minimum % price move from previous close
MIN_OPEN_MOVE_PCT       = 0.6     # Minimum % intraday move from today's Open (filters flat gaps)
MAX_CHASE_MOVE_PCT      = 3.8     # CE: skip BUY NOW if stock already moved > 3.8% from prev close
MIN_RUNWAY_PCT          = 1.2     # Skip trades blocked by an OI wall < 1.2% away
MIN_SCORE_TO_SHOW       = 65      # Minimum score (out of 100) to display
BUY_MIN_SCORE           = 80      # CE minimum score for BUY NOW trigger
AUTO_ROLL_DTE           = 6       # Auto-switch to next monthly expiry if <= 6 DTE

# Direction Filter
# True  = live alerts fire on CE only (PE logged silently as "PE PAPER")
# False = live alerts fire on CE (5-yr Champion rules) + STRICT QUALITY-ONLY PE (bearish market rules)
CE_ONLY_LIVE            = False

# Strict Quality-Only PE Gate (applies ONLY to PE trades; CE keeps exact 5-yr Champion rules untouched)
PE_QUALITY_ONLY         = True    # True = enforce stricter institutional quality & bearish-market filters on PE
PE_REQUIRE_BEARISH_NIFTY = True   # True = PE live alerts fire ONLY when Nifty is bearish (OpenChg <= -0.40%), NOT on flat chop days
PE_MIN_SCORE            = 85      # Higher conviction score required for PE (vs 80 for CE)
PE_MAX_BUY_IV           = 30.0    # Stricter IV cap for PE (blocks panic-inflated put premiums & news crashes)
PE_MIN_TURNOVER_CR      = 120.0   # Minimum Rs 120 Cr cash turnover (restricts PE to heavy institutional quality stocks)
PE_MIN_ATM_OPT_VOL      = 300     # Minimum ATM Put volume (lots) — 50% deeper than CE
PE_MIN_ATM_OPT_OI       = 300     # Minimum ATM Put OI (lots) — 50% deeper than CE
PE_MAX_SPREAD_PCT       = 1.5     # Tighter ATM Put bid-ask spread cap (vs 2.0% for CE)
PE_MAX_CHASE_MOVE_PCT   = 3.5     # Skip PE if stock already fell > 3.5% (avoids short-covering bounces)
PE_MIN_RUNWAY_PCT       = 1.8     # Require >= 1.8% clean runway to nearest Put OI support wall (vs 1.5% for CE)
PE_REQUIRE_CALL_WRITING = True    # Require active Call writing / Put unwinding near ATM (institutional bearish confirmation)
PE_MAX_TRADES_PER_DAY   = 0       # 0 = unlimited eligible PE trades per day

# Market Bias Filter (Nifty 50 Intraday Move from Today's Open — FLAT stays enabled!)
ENFORCE_NIFTY_BIAS      = True    # True = block counter-trend trades when Nifty trends intraday
NIFTY_BIAS_PCT          = 0.40    # >= +0.40% from Open: CE only | <= -0.40%: PE only | inside: Both (FLAT)

# Option Quality, IV, Liquidity & Spread Guards
MAX_BUY_IV              = 33.0    # Hard ATM IV% cap for BUY NOW (5-year sweet spot: 30-35%)
MIN_OPTION_PRICE        = 8.0     # Minimum ATM option price in Rs (blocks penny tick-size traps)
MAX_SPREAD_PCT          = 2.0     # Reject BUY NOW if ATM option bid-ask spread > 2.0%
MIN_ATM_OPT_VOL         = 200     # Minimum traded contracts (lots) on the ATM strike
MIN_ATM_OPT_OI          = 200     # Minimum open interest (lots) on the ATM strike
NEAR_ATM_STRIKES        = 4       # Compute PCR using ATM +/- 4 strikes (intraday active zone)

# 2-Scan Confirmation Settings
MIN_CONFIRM_MINS        = 3.0     # Wait at least 3 mins between Scan 1 & Scan 2
MAX_CONFIRM_MINS        = 45.0    # Previous scan expires after 45 mins
MIN_CONFIRM_SPOT_PCT    = 0.25    # Spot must extend >= 0.25% in trade direction on Scan 2

# Trading Window Lock (IST)
ENFORCE_TIME_WINDOW     = True
TRADE_START_HHMM        = (9, 35)   # 09:35 AM IST (skip opening chaos)
TRADE_END_HHMM          = (14, 15)  # 02:15 PM IST (leave room for move)

# Risk / Reward Framing (5-Year Grid #1: 20% SL / 30% T1 / +20% Breakeven Trail; #3 Runner T2: +40%)
SL_PCT                  = 0.20    # -20% hard option stop-loss
BE_TRIGGER_PCT          = 0.20    # Move SL to entry cost once Bid reaches +20% (0.0 to disable)
T1_PCT                  = 0.30    # +30% Target 1 (1:1.5 R:R — primary exit)
T2_PCT                  = 0.40    # +40% Target 2 (1:2.0 R:R — optional runner reference)
SPOT_SL_BUFFER_PCT      = 0.60    # Reference spot invalidation buffer (%)
REQUEST_DELAY_SEC       = 0.20    # Polite delay between Upstox option chain calls

# Paper-trade tracking and risk limits
SQUARE_OFF_HHMM         = (15, 10)  # Time exit for open paper trades
EXIT_CHECK_MINS         = 1         # Local loop: open paper trades check interval
REJECT_CHECK_MINS       = 3         # Local loop: rejected/PE-paper setups check interval
MAX_RISK_PER_TRADE      = 0         # 0 = no per-trade SL/margin restriction (defaults to 1 lot)
MAX_DAILY_LOSS          = 0         # 0 = no daily loss/SL-risk restriction
MAX_TRADES_PER_DAY      = 0         # 0 = unlimited eligible trades per day
FLAT_CHARGES_RS         = 60        # Conservative round-trip fixed fees estimate
TURNOVER_CHARGES_PCT    = 0.15      # Conservative % estimate (covers post-Apr-2026 0.15% sell STT + txn + GST)

# Cloud safeguard: NSE archives sometimes block GitHub datacenter IPs.
# False = keep scanning & add a "Verify F&O Ban" warning if fo_secban.csv is unreachable.
BLOCK_IF_BAN_LIST_FAILS = False

# Upstox API URLs
UPSTOX_BASE             = "https://api.upstox.com"
UPSTOX_INSTRUMENTS_URL  = "https://assets.upstox.com/market-quote/instruments/exchange/NSE.json.gz"
NIFTY_INDEX_KEY         = "NSE_INDEX|Nifty 50"
# =========================================================================================

IST = timezone(timedelta(hours=5, minutes=30))


def now_ist() -> datetime:
    return datetime.now(IST)


def is_within_trade_window(dt: datetime, force: bool = False) -> bool:
    if force or not ENFORCE_TIME_WINDOW:
        return True
    cur = (dt.hour, dt.minute)
    return TRADE_START_HHMM <= cur <= TRADE_END_HHMM


def get_work_dir() -> str:
    try:
        base = os.path.dirname(os.path.abspath(__file__))
        os.makedirs(os.path.join(base, "nse_cache"), exist_ok=True)
        return base
    except Exception:
        fallback = os.path.join(os.path.expanduser("~"), "FNO_Scanner")
        os.makedirs(os.path.join(fallback, "nse_cache"), exist_ok=True)
        return fallback


WORK_DIR     = get_work_dir()
CACHE_DIR    = os.path.join(WORK_DIR, "nse_cache")
STATE_FILE   = os.path.join(CACHE_DIR, "last_scan_state.json")
TRADES_FILE  = os.path.join(WORK_DIR, "paper_trades.csv")
SIGNALS_FILE = os.path.join(WORK_DIR, "signals_log.csv")
REJECTS_FILE = os.path.join(WORK_DIR, "rejected_tracking.csv")


def _resolve_upstox_token() -> str:
    """Read Upstox token from GitHub Secrets / env var first; fall back to local upstox token.txt."""
    tok = os.environ.get("UPSTOX_ANALYTICS_TOKEN", "").strip()
    if tok:
        return tok[7:].strip() if tok.lower().startswith("bearer ") else tok
    for fname in ("upstox token.txt", "upstox_token.txt"):
        fpath = os.path.join(WORK_DIR, fname)
        if os.path.exists(fpath):
            try:
                with open(fpath, "r", encoding="utf-8") as f:
                    raw = f.read().strip()
                if raw.lower().startswith("bearer "):
                    raw = raw[7:].strip()
                raw = raw.strip('"').strip("'").splitlines()[0].strip()
                if len(raw) > 30:
                    return raw
            except Exception:
                pass
    return ""


# Alert Channel Routing (Telegram sends all; Email sends all; SMS sends trade & test pings only)
EMAIL_ALERT_EVENTS      = {"BUY", "TRAIL", "EXIT", "REPORT", "TEST"}
SMS_ALERT_EVENTS        = {"BUY", "TRAIL", "EXIT", "TEST"}

# Credentials (GitHub Secrets / Env Vars; never hardcode tokens in this file)
UPSTOX_ANALYTICS_TOKEN  = _resolve_upstox_token()
TELEGRAM_BOT_TOKEN      = os.environ.get("TELEGRAM_BOT_TOKEN", "").strip()
TELEGRAM_CHAT_ID        = os.environ.get("TELEGRAM_CHAT_ID", "").strip()

# Free Email Option A — Brevo API (Recommended: 300 free emails/day, HTTPS, no card needed)
BREVO_API_KEY           = os.environ.get("BREVO_API_KEY", "").strip()
BREVO_SENDER_EMAIL      = os.environ.get("BREVO_SENDER_EMAIL", "").strip()

# Free Email Option B — Gmail SMTP Fallback (used automatically if BREVO_API_KEY is blank)
GMAIL_USER              = os.environ.get("GMAIL_USER", "").strip()
GMAIL_APP_PASS          = os.environ.get("GMAIL_APP_PASS", "").strip()

# Recipient Email(s) — comma-separated allowed (defaults to GMAIL_USER if using Gmail SMTP)
ALERT_EMAIL             = os.environ.get("ALERT_EMAIL", "").strip()

# Free Normal SMS via Spare Android Phone — SMSGate Cloud Server (sms-gate.app)
SMSGATE_USER            = os.environ.get("SMSGATE_USER", "").strip()
SMSGATE_PASS            = os.environ.get("SMSGATE_PASS", "").strip()
ALERT_PHONE             = os.environ.get("ALERT_PHONE", "").strip()
SMSGATE_SIM             = os.environ.get("SMSGATE_SIM", "").strip()  # Optional: "1" or "2" for dual-SIM phones
SMSGATE_URL             = os.environ.get("SMSGATE_URL", "https://api.sms-gate.app/3rdparty/v1/messages").strip()


def round_tick(price: float) -> float:
    """Round price to nearest NSE Rs 0.05 tick."""
    if price <= 0:
        return 0.0
    return round(round(price * 20.0) / 20.0, 2)


def to_float(val, default=0.0):
    try:
        return float(val) if val not in (None, "", "-") else default
    except (ValueError, TypeError):
        return default


def to_int(val, default=0) -> int:
    try:
        return int(float(val)) if val not in (None, "", "-") else default
    except (ValueError, TypeError):
        return default


def send_telegram(message: str) -> bool:
    """Send push notification to Telegram using stdlib only."""
    if not TELEGRAM_BOT_TOKEN or not TELEGRAM_CHAT_ID:
        print("[Info] Telegram credentials not set; skipping Telegram alert.")
        return False
    try:
        url = f"https://api.telegram.org/bot{TELEGRAM_BOT_TOKEN}/sendMessage"
        data = urllib.parse.urlencode({
            "chat_id": TELEGRAM_CHAT_ID,
            "text": message,
        }).encode("utf-8")
        req = urllib.request.Request(url, data=data, method="POST")
        with urllib.request.urlopen(req, timeout=12) as resp:
            resp.read()
        return True
    except Exception as exc:
        print(f"[Warn] Telegram alert failed: {exc}")
        return False


def _parse_phone_numbers(raw: str) -> list:
    """Normalize comma-separated Indian/E.164 phone numbers (e.g. 98XXXXXXXX -> +9198XXXXXXXX)."""
    phones = []
    for part in (raw or "").split(","):
        cleaned = "".join(ch for ch in part.strip() if ch.isdigit() or ch == "+")
        if not cleaned:
            continue
        if cleaned.startswith("+"):
            phones.append(cleaned)
        elif len(cleaned) == 10 and cleaned.isdigit():
            phones.append("+91" + cleaned)
        elif len(cleaned) == 11 and cleaned.startswith("0") and cleaned.isdigit():
            phones.append("+91" + cleaned[1:])
        elif len(cleaned) == 12 and cleaned.startswith("91") and cleaned.isdigit():
            phones.append("+" + cleaned)
        else:
            phones.append("+" + cleaned)
    return phones


def _parse_emails(raw: str) -> list:
    return [p.strip() for p in (raw or "").split(",") if p.strip() and "@" in p.strip()]


def send_email(subject: str, body: str):
    """
    Send alert email via Brevo HTTPS API (preferred) or Gmail SMTP fallback.
    Returns True if sent, False if configured & failed, None if not configured.
    """
    recipients = _parse_emails(ALERT_EMAIL)
    if not recipients and GMAIL_USER and "@" in GMAIL_USER:
        recipients = [GMAIL_USER]

    # Option A: Brevo Transactional Email API (300/day free, standard HTTPS)
    if BREVO_API_KEY and recipients:
        sender_email = BREVO_SENDER_EMAIL or recipients[0]
        payload = {
            "sender": {"name": "NSE F&O Scanner v4.3", "email": sender_email},
            "to": [{"email": r} for r in recipients],
            "subject": subject,
            "textContent": body,
        }
        try:
            req = urllib.request.Request(
                "https://api.brevo.com/v3/smtp/email",
                data=json.dumps(payload).encode("utf-8"),
                headers={
                    "api-key": BREVO_API_KEY,
                    "content-type": "application/json",
                    "accept": "application/json",
                    "User-Agent": "UpstoxFnOScanner/4.3",
                },
                method="POST",
            )
            with urllib.request.urlopen(req, timeout=15) as resp:
                resp.read()
            print(f"[Info] Email sent via Brevo to {', '.join(recipients)}")
            return True
        except urllib.error.HTTPError as exc:
            err_body = ""
            try:
                err_body = exc.read().decode("utf-8", errors="ignore")[:220]
            except Exception:
                pass
            print(f"[Warn] Brevo email failed (HTTP {exc.code}): {err_body}")
            return False
        except Exception as exc:
            print(f"[Warn] Brevo email failed: {exc}")
            return False

    # Option B: Gmail SMTP Fallback (requires 2FA App Password)
    if GMAIL_USER and GMAIL_APP_PASS and recipients:
        try:
            em = EmailMessage()
            em["Subject"] = subject
            em["From"] = f"NSE F&O Scanner v4.3 <{GMAIL_USER}>"
            em["To"] = ", ".join(recipients)
            em.set_content(body)
            with smtplib.SMTP_SSL("smtp.gmail.com", 465, timeout=15) as smtp:
                smtp.login(GMAIL_USER, GMAIL_APP_PASS)
                smtp.send_message(em)
            print(f"[Info] Email sent via Gmail SMTP to {', '.join(recipients)}")
            return True
        except Exception as exc:
            print(f"[Warn] Gmail SMTP email failed: {exc}")
            return False

    return None


def send_sms(text: str):
    """
    Send normal SMS through your spare Android phone running SMSGate (sms-gate.app).
    Returns True if queued/sent, False if configured & failed, None if not configured.
    """
    phones = _parse_phone_numbers(ALERT_PHONE)
    if not (SMSGATE_USER and SMSGATE_PASS and phones):
        return None

    payload = {
        "textMessage": {"text": text},
        "phoneNumbers": phones,
        "ttl": 300,
        "priority": 100,
    }
    sim_int = to_int(SMSGATE_SIM, 0)
    if sim_int in (1, 2):
        payload["simNumber"] = sim_int

    auth_b64 = base64.b64encode(f"{SMSGATE_USER}:{SMSGATE_PASS}".encode("utf-8")).decode("ascii")
    try:
        req = urllib.request.Request(
            SMSGATE_URL,
            data=json.dumps(payload).encode("utf-8"),
            headers={
                "Authorization": f"Basic {auth_b64}",
                "Content-Type": "application/json",
                "Accept": "application/json",
                "User-Agent": "UpstoxFnOScanner/4.3",
            },
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=15) as resp:
            resp.read()
        print(f"[Info] SMS queued via SMSGate to {', '.join(phones)}")
        return True
    except urllib.error.HTTPError as exc:
        err_body = ""
        try:
            err_body = exc.read().decode("utf-8", errors="ignore")[:220]
        except Exception:
            pass
        print(f"[Warn] SMSGate SMS failed (HTTP {exc.code}): {err_body}")
        return False
    except Exception as exc:
        print(f"[Warn] SMSGate SMS failed: {exc}")
        return False


def send_alerts(subject: str, message: str, sms_text: str = None, event: str = "BUY") -> dict:
    """Dispatch alert across Telegram, Email, and SMSGate according to event type."""
    res = {
        "telegram": send_telegram(message),
        "email": None,
        "sms": None,
    }
    if event in EMAIL_ALERT_EVENTS:
        res["email"] = send_email(subject, message)
    if event in SMS_ALERT_EVENTS:
        res["sms"] = send_sms(sms_text if sms_text is not None else message)
    return res


def upstox_get(path: str, params: dict = None, require_auth: bool = True, timeout: int = 15) -> dict:
    """Perform a GET request to Upstox API with retry on transient errors."""
    token = UPSTOX_ANALYTICS_TOKEN or _resolve_upstox_token()
    if require_auth and not token:
        raise RuntimeError("UPSTOX_ANALYTICS_TOKEN is missing. Add it to GitHub Secrets or env vars.")

    url = f"{UPSTOX_BASE}{path}"
    if params:
        url = f"{url}?{urllib.parse.urlencode(params)}"

    headers = {
        "Accept": "application/json",
        "User-Agent": "Mozilla/5.0 (compatible; UpstoxFnOScanner/4.3)",
    }
    if require_auth:
        headers["Authorization"] = f"Bearer {token}"

    last_err = None
    for attempt in range(3):
        try:
            req = urllib.request.Request(url, headers=headers, method="GET")
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as exc:
            body = ""
            try:
                body = exc.read().decode("utf-8", errors="ignore")[:300]
            except Exception:
                pass
            if exc.code in (401, 403):
                raise RuntimeError(f"Upstox auth failed (HTTP {exc.code}): {body}") from exc
            last_err = f"HTTP {exc.code}: {body}"
            if exc.code == 429 or exc.code >= 500:
                time.sleep(1.0 * (attempt + 1))
                continue
            raise RuntimeError(f"Upstox API error on {path}: {last_err}") from exc
        except Exception as exc:
            last_err = str(exc)
            time.sleep(0.8 * (attempt + 1))

    raise RuntimeError(f"Upstox API failed on {path}: {last_err}")


def check_nse_holiday(today_dt: datetime):
    """Return holiday description string if today is an NSE trading holiday, else None."""
    date_str = today_dt.strftime("%Y-%m-%d")
    try:
        payload = upstox_get(f"/v2/market/holidays/{date_str}", require_auth=False, timeout=10)
        rows = payload.get("data") or []
        for item in rows:
            htype = str(item.get("holiday_type", "")).upper()
            closed = [str(x).upper() for x in (item.get("closed_exchanges") or [])]
            if htype == "TRADING_HOLIDAY" and ("NSE" in closed or "NFO" in closed):
                return item.get("description") or "NSE Trading Holiday"
    except Exception as exc:
        print(f"[Warn] Holiday check skipped: {exc}")
    return None


def parse_expiry_ymd(raw_exp):
    """Parse Upstox instrument expiry (epoch ms or string) into YYYY-MM-DD."""
    if raw_exp is None or raw_exp == "":
        return None
    if isinstance(raw_exp, (int, float)):
        ts_sec = raw_exp / 1000.0 if raw_exp > 1e11 else float(raw_exp)
        return datetime.fromtimestamp(ts_sec, tz=IST).strftime("%Y-%m-%d")
    s = str(raw_exp).strip()
    if s.isdigit():
        num = float(s)
        ts_sec = num / 1000.0 if num > 1e11 else num
        return datetime.fromtimestamp(ts_sec, tz=IST).strftime("%Y-%m-%d")
    for fmt in ("%Y-%m-%d", "%d-%b-%Y", "%d-%m-%Y"):
        try:
            return datetime.strptime(s, fmt).strftime("%Y-%m-%d")
        except ValueError:
            pass
    return None


def load_fno_master(today_dt: datetime) -> dict:
    """Download & parse Upstox NSE.json.gz once per day, caching a compact F&O stock master JSON."""
    today_str = today_dt.strftime("%Y-%m-%d")
    master_file = os.path.join(CACHE_DIR, f"upstox_fno_master_{today_str}.json")
    if os.path.exists(master_file):
        try:
            with open(master_file, "r", encoding="utf-8") as f:
                cached = json.load(f)
            if cached.get("stocks"):
                return cached
        except Exception:
            pass

    for fn in os.listdir(CACHE_DIR):
        if fn.startswith("upstox_fno_master_") and fn != os.path.basename(master_file):
            try:
                os.remove(os.path.join(CACHE_DIR, fn))
            except Exception:
                pass

    print("Downloading daily Upstox NSE instruments master...")
    req = urllib.request.Request(
        UPSTOX_INSTRUMENTS_URL,
        headers={"User-Agent": "Mozilla/5.0", "Accept-Encoding": "gzip"},
    )
    with urllib.request.urlopen(req, timeout=30) as resp:
        raw_bytes = resp.read()
    data = json.loads(gzip.decompress(raw_bytes).decode("utf-8"))

    eq_by_symbol = {}
    eq_by_key = {}
    for item in data:
        if item.get("segment") == "NSE_EQ" and item.get("instrument_type") == "EQ":
            sym = str(item.get("trading_symbol") or "").strip().upper()
            ikey = str(item.get("instrument_key") or "").strip()
            if sym and ikey:
                eq_by_symbol[sym] = ikey
                eq_by_key[ikey] = sym

    stocks = {}
    nifty_fut_expiries = set()

    for item in data:
        if item.get("segment") != "NSE_FO":
            continue
        itype = str(item.get("instrument_type") or "").upper()
        exp_ymd = parse_expiry_ymd(item.get("expiry"))
        if not exp_ymd or exp_ymd < today_str:
            continue

        u_sym = str(item.get("underlying_symbol") or item.get("asset_symbol") or "").strip().upper()
        u_key = str(item.get("underlying_key") or item.get("asset_key") or "").strip()

        if u_sym == "NIFTY" and itype == "FUT":
            nifty_fut_expiries.add(exp_ymd)

        if itype not in ("CE", "PE"):
            continue

        u_type = str(item.get("underlying_type") or item.get("asset_type") or "").upper()
        if u_type == "INDEX" or u_key.startswith("NSE_INDEX|"):
            continue

        if u_key.startswith("NSE_EQ|") and u_key in eq_by_key:
            sym = eq_by_key[u_key]
            eq_key = u_key
        elif u_sym in eq_by_symbol:
            sym = u_sym
            eq_key = eq_by_symbol[u_sym]
        else:
            continue

        lot = to_int(item.get("lot_size"))
        entry = stocks.setdefault(sym, {"eq_key": eq_key, "lot_size": lot, "expiries": set()})
        if lot > 0 and entry["lot_size"] <= 0:
            entry["lot_size"] = lot
        entry["expiries"].add(exp_ymd)

    clean_stocks = {}
    for sym, info in stocks.items():
        exps = sorted(info["expiries"])
        if exps and info["lot_size"] > 0:
            clean_stocks[sym] = {
                "eq_key": info["eq_key"],
                "lot_size": info["lot_size"],
                "expiries": exps,
            }

    master = {
        "date": today_str,
        "stocks": clean_stocks,
        "nifty_expiries": sorted(nifty_fut_expiries),
    }
    with open(master_file, "w", encoding="utf-8") as f:
        json.dump(master, f)
    print(f"Loaded {len(clean_stocks)} NSE F&O stocks from Upstox master.")
    return master


def fetch_fno_ban_list():
    """Best-effort fetch of NSE F&O ban list; returns None on error."""
    urls = [
        "https://nsearchives.nseindia.com/content/fo/fo_secban.csv",
        "https://archives.nseindia.com/content/fo/fo_secban.csv",
    ]
    headers = {
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 Chrome/126.0 Safari/537.36",
        "Accept": "text/csv,*/*",
        "Referer": "https://www.nseindia.com/",
    }
    for url in urls:
        try:
            req = urllib.request.Request(url, headers=headers)
            with urllib.request.urlopen(req, timeout=6) as resp:
                text = resp.read().decode("utf-8", errors="ignore")
            banned = set()
            for line in text.splitlines():
                parts = [p.strip() for p in line.split(",")]
                if len(parts) >= 2 and parts[0].isdigit():
                    sym = parts[1].upper()
                    if sym:
                        banned.add(sym)
            if banned or "ban" in text[:250].lower():
                return banned
        except Exception as exc:
            print(f"[Warn] Ban list fetch failed ({url.split('/')[2]}): {exc}")
    return None


def fetch_full_quotes_batch(instrument_keys: list) -> dict:
    """Fetch Upstox v2 full market quotes in safe chunks of 80 keys."""
    out = {}
    chunk_size = 80
    for i in range(0, len(instrument_keys), chunk_size):
        chunk = instrument_keys[i : i + chunk_size]
        resp = upstox_get("/v2/market-quote/quotes", {"instrument_key": ",".join(chunk)})
        data = resp.get("data") or {}
        for k, item in data.items():
            if not isinstance(item, dict):
                continue
            tok = str(item.get("instrument_token") or "").strip()
            if tok:
                out[tok] = item
            out[k] = item
        if i + chunk_size < len(instrument_keys):
            time.sleep(0.15)
    return out


def quote_prev_close(q: dict, ltp: float) -> float:
    """Derive previous close reliably from Upstox full quote."""
    net_chg = q.get("net_change")
    if net_chg is not None and ltp > 0:
        pc = ltp - to_float(net_chg)
        if pc > 0:
            return pc
    ohlc = q.get("ohlc") or {}
    return to_float(ohlc.get("close"))


def classify_nifty_regime(open_chg_pct: float) -> tuple:
    if open_chg_pct >= NIFTY_BIAS_PCT:
        return "CE", "BULLISH (CE ONLY)"
    if open_chg_pct <= -NIFTY_BIAS_PCT:
        return "PE", "BEARISH (PE ONLY)"
    return "BOTH", "FLAT (BOTH)"


def parse_nifty_status(quotes_map: dict):
    q = quotes_map.get(NIFTY_INDEX_KEY) or quotes_map.get("NSE_INDEX:Nifty 50")
    if not q:
        return None
    ltp = to_float(q.get("last_price"))
    if ltp <= 0:
        return None
    ohlc = q.get("ohlc") or {}
    open_px = to_float(ohlc.get("open"))
    prev_close = quote_prev_close(q, ltp)
    if prev_close <= 0:
        return None

    pchange = round(((ltp - prev_close) / prev_close) * 100.0, 2)
    open_chg = round(((ltp - open_px) / open_px) * 100.0, 2) if open_px > 0 else pchange
    allowed, regime = classify_nifty_regime(open_chg)
    return {
        "chg_pct": pchange,
        "open_chg_pct": open_chg,
        "spot": round(ltp, 2),
        "open": round(open_px, 2),
        "allowed": allowed,
        "regime": regime,
    }


def get_liquid_fno_movers(master_stocks: dict, quotes_map: dict, banned_syms: set) -> list:
    records = []
    skipped_ban = 0
    fetched = 0

    for sym, info in master_stocks.items():
        if sym in banned_syms:
            skipped_ban += 1
            continue
        q = quotes_map.get(info["eq_key"])
        if not q:
            continue
        fetched += 1

        ltp = to_float(q.get("last_price"))
        if ltp <= 0:
            continue
        ohlc = q.get("ohlc") or {}
        open_px = to_float(ohlc.get("open"), ltp)
        high_px = to_float(ohlc.get("high"), ltp)
        low_px = to_float(ohlc.get("low"), ltp)
        prev_close = quote_prev_close(q, ltp)
        if prev_close <= 0:
            continue

        pchange = ((ltp - prev_close) / prev_close) * 100.0
        if abs(pchange) < MIN_ABS_MOVE_PCT:
            continue

        vol = to_int(q.get("volume"))
        avg_px = to_float(q.get("average_price")) or ltp
        val_cr = (vol * avg_px) / 1e7
        range_pos = ((ltp - low_px) / (high_px - low_px)) if high_px > low_px else 0.5
        open_chg_pct = ((ltp - open_px) / open_px * 100.0) if open_px > 0 else 0.0

        records.append({
            "Symbol": sym,
            "EqKey": info["eq_key"],
            "LotSize": info["lot_size"],
            "Expiries": info["expiries"],
            "Spot": round(ltp, 2),
            "Open": round(open_px, 2),
            "Spot_Chg%": round(pchange, 2),
            "Open_Chg%": round(open_chg_pct, 2),
            "RangePos": round(range_pos, 2),
            "Volume": vol,
            "Turnover_Cr": round(val_cr, 1),
        })

    ban_note = f" | {skipped_ban} in F&O Ban skipped" if skipped_ban else ""
    print(f"Fetched {fetched} F&O | {len(records)} moved >= {MIN_ABS_MOVE_PCT}%{ban_note}")
    records.sort(key=lambda x: x["Turnover_Cr"], reverse=True)
    return records[:TOP_N_LIQUID_MOVERS] if TOP_N_LIQUID_MOVERS > 0 else records


def extract_upstox_option_metrics(side: dict, lot_size: int) -> dict:
    """Extract LTP, Bid, Ask, Spread%, Volume (lots), OI (lots), dOI (lots), and IV."""
    md = (side or {}).get("market_data") or {}
    greeks = (side or {}).get("option_greeks") or {}

    ltp = to_float(md.get("ltp"))
    bid = to_float(md.get("bid_price"))
    ask = to_float(md.get("ask_price"))
    if ltp <= 0 and bid > 0 and ask > 0:
        ltp = round((bid + ask) / 2.0, 2)

    spread_pct = -1.0
    if bid > 0 and ask >= bid and ltp > 0:
        spread_pct = round(((ask - bid) / ltp) * 100.0, 2)

    lot = max(1, int(lot_size))
    vol_lots = int(round(to_float(md.get("volume")) / lot))
    oi_lots = int(round(to_float(md.get("oi")) / lot))
    prev_oi_lots = int(round(to_float(md.get("prev_oi")) / lot))
    doi_lots = oi_lots - prev_oi_lots
    iv = to_float(greeks.get("iv"))

    return {
        "ltp": round(ltp, 2),
        "bid": round(bid, 2),
        "ask": round(ask, 2),
        "spread_pct": spread_pct,
        "opt_vol": vol_lots,
        "opt_oi": oi_lots,
        "opt_doi": doi_lots,
        "iv": round(iv, 1),
    }


def fetch_option_chain_rows(eq_key: str, expiry_ymd: str) -> list:
    try:
        resp = upstox_get("/v2/option/chain", {
            "instrument_key": eq_key,
            "expiry_date": expiry_ymd,
        })
        rows = resp.get("data") or []
        return [r for r in rows if str(r.get("expiry") or "") == expiry_ymd]
    except Exception as exc:
        print(f"[Warn] Option chain failed for {eq_key} ({expiry_ymd}): {exc}")
        return []


def strike_quote(rows: list, strike: float, direction: str, lot_size: int) -> dict:
    key = "call_options" if direction == "CE" else "put_options"
    for r in rows:
        if to_float(r.get("strike_price")) == strike:
            return extract_upstox_option_metrics(r.get(key) or {}, lot_size)
    return extract_upstox_option_metrics({}, lot_size)


def parse_option_chain(eq_key: str, expiry_ymd: str, spot: float, direction: str, lot_size: int):
    rows = fetch_option_chain_rows(eq_key, expiry_ymd)
    if not rows:
        return None

    strikes = sorted({to_float(r.get("strike_price")) for r in rows if to_float(r.get("strike_price")) > 0})
    if not strikes:
        return None

    atm_strike = min(strikes, key=lambda s: abs(s - spot))
    atm_idx = strikes.index(atm_strike)

    pcr_strikes = set(strikes[max(0, atm_idx - NEAR_ATM_STRIKES) : atm_idx + NEAR_ATM_STRIKES + 1])
    doi_strikes = set(strikes[max(0, atm_idx - 1) : atm_idx + 2])

    near_ce_oi, near_pe_oi = 0, 0
    near_ce_doi, near_pe_doi = 0, 0
    atm_quote = extract_upstox_option_metrics({}, lot_size)
    max_call_oi, call_wall = -1, None
    max_put_oi, put_wall = -1, None

    for r in rows:
        strike = to_float(r.get("strike_price"))
        ce_m = extract_upstox_option_metrics(r.get("call_options") or {}, lot_size)
        pe_m = extract_upstox_option_metrics(r.get("put_options") or {}, lot_size)

        if strike in pcr_strikes:
            near_ce_oi += ce_m["opt_oi"]
            near_pe_oi += pe_m["opt_oi"]

        if strike in doi_strikes:
            near_ce_doi += ce_m["opt_doi"]
            near_pe_doi += pe_m["opt_doi"]

        if strike == atm_strike:
            atm_quote = ce_m if direction == "CE" else pe_m

        if strike > spot and ce_m["opt_oi"] > max_call_oi:
            max_call_oi = ce_m["opt_oi"]
            call_wall = strike
        if strike < spot and pe_m["opt_oi"] > max_put_oi:
            max_put_oi = pe_m["opt_oi"]
            put_wall = strike

    near_pcr = round(near_pe_oi / near_ce_oi, 2) if near_ce_oi > 0 else 1.0

    return {
        "Rows": rows,
        "Near_PCR": near_pcr,
        "ATM": atm_strike,
        "Near_CE_dOI": near_ce_doi,
        "Near_PE_dOI": near_pe_doi,
        "ATM_IV": atm_quote["iv"],
        "ATM_LTP": atm_quote["ltp"],
        "ATM_Bid": atm_quote["bid"],
        "ATM_Ask": atm_quote["ask"],
        "Spread%": atm_quote["spread_pct"],
        "Opt_Vol": atm_quote["opt_vol"],
        "Opt_OI": atm_quote["opt_oi"],
        "CallWall": call_wall,
        "PutWall": put_wall,
    }


def load_prev_state():
    if not os.path.exists(STATE_FILE):
        return {}, -1.0
    try:
        with open(STATE_FILE, "r", encoding="utf-8") as f:
            state = json.load(f)
        today_str = now_ist().strftime("%Y-%m-%d")
        if state.get("date") != today_str:
            return {}, -1.0
        now_ts = time.time()
        file_ts = to_float(state.get("ts"))
        elapsed_mins = (now_ts - file_ts) / 60.0 if file_ts > 0 else -1.0
        valid_stocks = {}
        for sym, rec in (state.get("stocks") or {}).items():
            if not isinstance(rec, dict):
                continue
            anchor_ts = to_float(rec.get("ts"), file_ts)
            if anchor_ts <= 0:
                continue
            age_mins = (now_ts - anchor_ts) / 60.0
            if 0.0 <= age_mins <= MAX_CONFIRM_MINS:
                entry = dict(rec)
                entry["ts"] = anchor_ts
                valid_stocks[sym] = entry
        return valid_stocks, elapsed_mins
    except Exception:
        return {}, -1.0


def save_current_state(prev_stocks: dict, results: list):
    """Preserve each qualified stock's original sticky anchor for up to MAX_CONFIRM_MINS."""
    now_ts = time.time()
    merged = {}
    for sym, rec in (prev_stocks or {}).items():
        anchor_ts = to_float(rec.get("ts"))
        if anchor_ts > 0 and 0.0 <= (now_ts - anchor_ts) / 60.0 <= MAX_CONFIRM_MINS:
            merged[sym] = dict(rec)

    anchorable_actions = {
        "WATCH 1/2", "HOLD/FLAT", "BUY NOW", "BUY (CHK IV)",
        "OUT OF TIME", "SKIP HIGH IV", "PE PAPER",
    }
    for r in results:
        if r.get("Action") not in anchorable_actions:
            continue
        sym = r["Symbol"]
        old = merged.get(sym)
        old_ts = to_float(old.get("ts")) if old else 0.0
        old_valid = bool(
            old
            and old.get("Bias") == r["Bias"]
            and old_ts > 0
            and 0.0 <= (now_ts - old_ts) / 60.0 <= MAX_CONFIRM_MINS
        )
        if old_valid:
            # Keep original Spot, ATM_LTP, Strike, Expiry & timestamp so HOLD/FLAT never resets baseline
            old["Score"] = max(to_int(old.get("Score")), to_int(r.get("Score")))
            merged[sym] = old
        else:
            merged[sym] = {
                "ts": now_ts,
                "Bias": r["Bias"],
                "Spot": r["Spot"],
                "Score": r["Score"],
                "ATM_LTP": r["ATM_LTP"],
                "Strike": r["Strike"],
                "Expiry": r["Expiry"],
            }

    payload = {
        "date": now_ist().strftime("%Y-%m-%d"),
        "ts": now_ts,
        "stocks": merged,
    }
    with open(STATE_FILE, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2)


def select_expiry(expiry_ymds: list, mode: str, today_dt: datetime):
    near_ymd = expiry_ymds[0]
    near_dt = datetime.strptime(near_ymd, "%Y-%m-%d")
    dte = (near_dt.date() - today_dt.date()).days

    if mode == "auto" and dte <= AUTO_ROLL_DTE and len(expiry_ymds) > 1:
        nxt_ymd = expiry_ymds[1]
        nxt_dt = datetime.strptime(nxt_ymd, "%Y-%m-%d")
        return nxt_ymd, nxt_dt.strftime("%d-%b-%Y"), f"Auto-rolled ({dte} DTE)"
    return near_ymd, near_dt.strftime("%d-%b-%Y"), f"{dte} DTE"


def score_and_build_order(
    row: dict,
    oc: dict,
    nifty_info,
    prev_stocks: dict,
    in_trade_window: bool,
    expiry_disp: str,
):
    spot = row["Spot"]
    direction = "CE" if row["Spot_Chg%"] > 0 else "PE"

    wall = oc["CallWall"] if direction == "CE" else oc["PutWall"]
    if wall:
        runway_pct = ((wall - spot) / spot * 100.0) if direction == "CE" else ((spot - wall) / spot * 100.0)
    else:
        runway_pct = 2.0

    if runway_pct < MIN_RUNWAY_PCT:
        return None

    score = 0
    nifty_ok = nifty_info is not None
    nifty_chg = nifty_info["chg_pct"] if nifty_ok else 0.0
    nifty_open_chg = nifty_info["open_chg_pct"] if nifty_ok else 0.0
    allowed_side = nifty_info["allowed"] if nifty_ok else "BOTH"

    if not nifty_ok:
        nifty_align = "UNKNOWN"
    elif allowed_side == "BOTH":
        nifty_align = "FLAT"
    elif allowed_side == direction:
        nifty_align = "WITH"
    else:
        nifty_align = "AGAINST"

    nifty_bias_ok = (not ENFORCE_NIFTY_BIAS) or (nifty_align != "AGAINST")

    # 1. Relative Strength vs Nifty 50 (Max 20)
    rs = 0.0
    if nifty_ok:
        rs = (row["Spot_Chg%"] - nifty_chg) if direction == "CE" else (nifty_chg - row["Spot_Chg%"])

    if nifty_align == "WITH":
        if rs >= 1.2:
            score += 20
        elif rs >= 0.7:
            score += 15
        elif rs >= 0.3:
            score += 10
        elif rs >= 0.0:
            score += 5
    elif nifty_align == "AGAINST":
        if rs >= 2.0:
            score += 10
        elif rs >= 1.5:
            score += 5
    else:
        if rs >= 1.5:
            score += 20
        elif rs >= 1.0:
            score += 15
        elif rs >= 0.5:
            score += 10

    # 2. Price Structure, Intraday Open-Move & Non-Exhaustion (Max 20)
    open_chg = row["Open_Chg%"]
    open_aligned = (open_chg >= MIN_OPEN_MOVE_PCT) if direction == "CE" else (open_chg <= -MIN_OPEN_MOVE_PCT)

    if direction == "CE":
        if row["RangePos"] >= 0.85:
            score += 8
        elif row["RangePos"] >= 0.70:
            score += 4
    else:
        if row["RangePos"] <= 0.15:
            score += 8
        elif row["RangePos"] <= 0.30:
            score += 4

    if open_aligned:
        score += 7
    elif (direction == "CE" and open_chg > 0) or (direction == "PE" and open_chg < 0):
        score += 3

    abs_chg = abs(row["Spot_Chg%"])
    if 1.0 <= abs_chg <= 3.5:
        score += 5
    elif abs_chg > 4.8:
        score -= 5

    # 3. Cash Liquidity / Turnover (Max 15)
    if row["Turnover_Cr"] >= 250:
        score += 15
    elif row["Turnover_Cr"] >= 100:
        score += 10
    elif row["Turnover_Cr"] >= 50:
        score += 5

    # 4. Near-ATM Option Chain PCR Alignment (Max 20)
    pcr = oc["Near_PCR"]
    if direction == "CE":
        if pcr >= 1.15:
            score += 20
        elif pcr >= 0.90:
            score += 14
        elif pcr >= 0.70:
            score += 8
    else:
        if 0 < pcr <= 0.65:
            score += 20
        elif 0 < pcr <= 0.85:
            score += 14
        elif 0 < pcr <= 1.0:
            score += 8

    # 5. Near-ATM (ATM +/- 1) Writing / Short Covering & Wall Runway (Max 15)
    ce_doi = oc["Near_CE_dOI"]
    pe_doi = oc["Near_PE_dOI"]
    if direction == "CE" and ((pe_doi > ce_doi and pe_doi > 0) or (ce_doi < 0 and pe_doi >= 0)):
        score += 8
    elif direction == "PE" and ((ce_doi > pe_doi and ce_doi > 0) or (pe_doi < 0 and ce_doi >= 0)):
        score += 8

    if runway_pct >= 1.5:
        score += 7
    elif runway_pct >= 1.2:
        score += 4

    # 6. ATM Implied Volatility (Max 10)
    iv = oc["ATM_IV"]
    atm_lbl = int(oc["ATM"]) if oc["ATM"] == int(oc["ATM"]) else oc["ATM"]
    if iv <= 0:
        score += 2
    elif iv <= 35:
        score += 10
    elif iv <= 50:
        score += 6
    else:
        score += 2

    # Side-specific thresholds (CE keeps 5-yr Champion rules; PE enforces strict Quality-Only rules)
    is_pe_strict = (direction == "PE" and PE_QUALITY_ONLY)
    eff_min_score  = PE_MIN_SCORE if is_pe_strict else BUY_MIN_SCORE
    eff_max_iv     = PE_MAX_BUY_IV if is_pe_strict else MAX_BUY_IV
    eff_max_spread = PE_MAX_SPREAD_PCT if is_pe_strict else MAX_SPREAD_PCT
    eff_min_vol    = PE_MIN_ATM_OPT_VOL if is_pe_strict else MIN_ATM_OPT_VOL
    eff_min_oi     = PE_MIN_ATM_OPT_OI if is_pe_strict else MIN_ATM_OPT_OI
    eff_max_chase  = PE_MAX_CHASE_MOVE_PCT if is_pe_strict else MAX_CHASE_MOVE_PCT
    eff_min_runway = PE_MIN_RUNWAY_PCT if is_pe_strict else 1.5

    # Option Price Floor, Liquidity & Spread Gate
    spread_pct = oc["Spread%"]
    opt_vol = oc["Opt_Vol"]
    opt_oi = oc["Opt_OI"]
    ltp = oc["ATM_LTP"]
    entry_px = round_tick(oc["ATM_Ask"]) if spread_pct >= 0 else 0.0

    liq_issues = []
    if spread_pct < 0:
        liq_issues.append("NoBidAsk")
    if spread_pct > eff_max_spread:
        liq_issues.append(f"Spr>{eff_max_spread}%")
    if opt_vol < eff_min_vol:
        liq_issues.append(f"Vol<{eff_min_vol}")
    if opt_oi < eff_min_oi:
        liq_issues.append(f"OI<{eff_min_oi}")
    ref_px = entry_px if entry_px > 0 else ltp
    if MIN_OPTION_PRICE > 0 and (ref_px <= 0 or ref_px < MIN_OPTION_PRICE):
        liq_issues.append(f"Px<{MIN_OPTION_PRICE:.0f}")
    if is_pe_strict and row["Turnover_Cr"] < PE_MIN_TURNOVER_CR:
        liq_issues.append(f"Turn<{int(PE_MIN_TURNOVER_CR)}Cr")
    opt_liq_ok = len(liq_issues) == 0

    pe_writing_ok = (
        (not is_pe_strict)
        or (not PE_REQUIRE_CALL_WRITING)
        or ((ce_doi > pe_doi and ce_doi > 0) or (pe_doi < 0 and ce_doi >= 0))
    )
    pe_bear_nifty_ok = (
        (not is_pe_strict)
        or (not PE_REQUIRE_BEARISH_NIFTY)
        or (nifty_align == "WITH")
    )

    sl_px   = round_tick(entry_px * (1.0 - SL_PCT)) if entry_px > 0 else 0.0
    be_px   = round_tick(entry_px * (1.0 + BE_TRIGGER_PCT)) if (entry_px > 0 and BE_TRIGGER_PCT > 0) else 0.0
    t1_px   = round_tick(entry_px * (1.0 + T1_PCT)) if entry_px > 0 else 0.0
    t2_px   = round_tick(entry_px * (1.0 + T2_PCT)) if entry_px > 0 else 0.0
    spot_sl = round_tick(
        spot * (1.0 - SPOT_SL_BUFFER_PCT / 100.0)
        if direction == "CE"
        else spot * (1.0 + SPOT_SL_BUFFER_PCT / 100.0)
    )

    strong_pos  = (direction == "CE" and row["RangePos"] >= 0.80) or (direction == "PE" and row["RangePos"] <= 0.20)
    not_chasing = abs_chg <= eff_max_chase

    prev = prev_stocks.get(row["Symbol"])
    structure_ok = strong_pos and open_aligned and not_chasing and runway_pct >= eff_min_runway and pe_writing_ok
    base_qualified = score >= eff_min_score and structure_ok

    spot_confirmed = False
    opt_confirmed = False

    if not nifty_bias_ok and structure_ok and score >= MIN_SCORE_TO_SHOW:
        action = "AGAINST NIFTY"
    elif is_pe_strict and not pe_bear_nifty_ok and structure_ok and score >= MIN_SCORE_TO_SHOW:
        action = "PE NEED BEAR"
    elif base_qualified:
        if not opt_liq_ok:
            action = "ILLIQUID"
        elif (
            prev
            and prev.get("Bias") == direction
            and prev.get("Score", 0) >= eff_min_score
            and MIN_CONFIRM_MINS <= ((time.time() - to_float(prev.get("ts"))) / 60.0) <= MAX_CONFIRM_MINS
        ):
            prev_spot = to_float(prev.get("Spot"))
            prev_ltp  = to_float(prev.get("ATM_LTP"))
            same_now = 0.0
            if prev.get("Expiry") == expiry_disp:
                same_now = strike_quote(oc["Rows"], to_float(prev.get("Strike")), direction, row["LotSize"])["ltp"]
            spot_ext_pct = (
                ((spot - prev_spot) / prev_spot * 100.0)
                if (direction == "CE" and prev_spot > 0)
                else (((prev_spot - spot) / prev_spot * 100.0) if prev_spot > 0 else 0.0)
            )
            spot_confirmed = spot_ext_pct >= MIN_CONFIRM_SPOT_PCT
            opt_confirmed  = (prev_ltp > 0 and same_now > prev_ltp)

            if spot_confirmed and opt_confirmed:
                if not in_trade_window:
                    action = "OUT OF TIME"
                elif iv > eff_max_iv:
                    action = "SKIP HIGH IV"
                elif CE_ONLY_LIVE and direction == "PE":
                    action = "PE PAPER"
                elif iv <= 0:
                    action = "BUY (CHK IV)"
                else:
                    action = "BUY NOW"
            else:
                action = "HOLD/FLAT"
        else:
            action = "WATCH 1/2"
    else:
        action = "SKIP"

    if not nifty_ok and action != "SKIP":
        action = "DATA FAIL"

    why = []
    if action == "AGAINST NIFTY":
        why.append(f"against Nifty (open {nifty_open_chg:+.2f}%)")
        if not opt_liq_ok:
            why.append(",".join(liq_issues))
    elif action == "PE NEED BEAR":
        why.append(f"Nifty flat ({nifty_open_chg:+.2f}%); PE requires Nifty <= -{NIFTY_BIAS_PCT:.2f}%")
    elif action == "SKIP":
        if not nifty_bias_ok:
            why.append(f"against Nifty (open {nifty_open_chg:+.2f}%)")
        if is_pe_strict and not pe_bear_nifty_ok:
            why.append(f"PE needs bearish Nifty ({nifty_open_chg:+.2f}%)")
        if score < eff_min_score:
            why.append(f"score {score}<{eff_min_score}")
        if not strong_pos:
            why.append(f"range {row['RangePos']:.2f} needs " + (">=0.80" if direction == "CE" else "<=0.20"))
        if not open_aligned:
            why.append(f"open move {open_chg:+.2f}% too small")
        if not not_chasing:
            why.append(f"already moved {abs_chg:.1f}%>{eff_max_chase:.1f}%")
        if runway_pct < eff_min_runway:
            why.append(f"wall only {runway_pct:.1f}%<{eff_min_runway:.1f}% away")
        if not pe_writing_ok:
            why.append("no active Call writing near ATM")
    elif action == "ILLIQUID":
        why.append(",".join(liq_issues))
    elif action == "SKIP HIGH IV":
        why.append(f"IV {iv:.1f}%>{eff_max_iv:.0f}%")
    elif action == "PE PAPER":
        why.append("CE_ONLY_LIVE=True (tracked silently)")
    elif action == "WATCH 1/2":
        why.append("waiting for 2nd scan")
    elif action == "HOLD/FLAT":
        if not spot_confirmed:
            why.append("spot did not extend enough")
        if not opt_confirmed:
            why.append("premium did not rise")

    return {
        "Why": "; ".join(why),
        "Strike": oc["ATM"],
        "Expiry": expiry_disp,
        "RS": round(rs, 2),
        "NiftyOpenChg%": nifty_open_chg if nifty_ok else "",
        "NiftyAlign": nifty_align,
        "Turnover_Cr": row["Turnover_Cr"],
        "CE_dOI": ce_doi,
        "PE_dOI": pe_doi,
        "Action": action,
        "Score": score,
        "Bias": direction,
        "Symbol": row["Symbol"],
        "Spot": spot,
        "Chg%": row["Spot_Chg%"],
        "OpenChg%": open_chg,
        "Rng": row["RangePos"],
        "NearPCR": pcr,
        "Wall": int(wall) if wall else "-",
        "Run%": round(runway_pct, 1),
        "IV%": iv if iv > 0 else "N/A",
        "Spread%": spread_pct if spread_pct >= 0 else "N/A",
        "OptVol": opt_vol,
        "LiqNote": ",".join(liq_issues) if liq_issues else "OK",
        "Play": f"{atm_lbl} {direction}",
        "ATM_LTP": ltp,
        "Entry": entry_px,
        "SL": sl_px,
        "BE_Px": be_px,
        "SpotSL": spot_sl,
        "T1": t1_px,
        "T2": t2_px,
    }


def print_mobile_cards(title: str, items: list):
    print("\n" + "=" * 48)
    print(f" {title}")
    print("=" * 48)
    if not items:
        print(" None qualified.")
        return

    hot_actions = ("BUY NOW", "BUY (CHK IV)")
    for r in items:
        tag = f">>> {r['Action']} <<<" if r["Action"] in hot_actions else f"[{r['Action']}]"
        iv_txt = f"{r['IV%']}%" if r["IV%"] != "N/A" else "N/A"
        spr_txt = f"{r['Spread%']}%" if r["Spread%"] != "N/A" else "N/A"

        print(f"{tag} {r['Symbol']} | Sc:{r['Score']} | Nft:{r['NiftyAlign']}")
        if r.get("Why"):
            print(f" Why: {r['Why']}")
        print(f" Spot:{r['Spot']} (Cls:{r['Chg%']:+.2f}% Opn:{r['OpenChg%']:+.2f}%) Rng:{r['Rng']:.2f}")
        print(f" Play:{r['Play']} | PCR:{r['NearPCR']} | IV:{iv_txt} | Spr:{spr_txt}")
        print(f" Wall:{r['Wall']} ({r['Run%']}%) | Vol:{r['OptVol']} lots | Liq:{r['LiqNote']}")
        if r.get("Lots"):
            print(f" Qty:{r['Lots']} lot(s) x {r['LotSize']} | Risk: Rs {r['Risk_Rs']:.0f}")
        be_txt = f" | BE@{int(BE_TRIGGER_PCT*100)}%:{r['BE_Px']:.2f}" if r.get("BE_Px") else ""
        print(f" BUY:{r['Entry']:.2f} | OptSL:{r['SL']:.2f}{be_txt} | SpotRef:{r['SpotSL']:.2f}")
        print(f" T1(+30%):{r['T1']:.2f} | T2(+40%):{r['T2']:.2f}")
        print("-" * 48)


TRADE_COLS = [
    "Date", "Time", "Symbol", "Bias", "Expiry", "Strike", "LotSize", "Lots",
    "Entry", "SL", "BE_Px", "BE_Armed", "T1", "Status", "ExitTime", "Exit", "Net_Rs",
]
SIGNAL_COLS = [
    "Date", "Time", "Action", "Symbol", "Bias", "Expiry", "Strike", "Score",
    "Spot", "Chg%", "OpenChg%", "Rng", "RS", "NiftyOpenChg%", "NiftyAlign",
    "Turnover_Cr", "NearPCR", "CE_dOI", "PE_dOI", "Run%", "IV%", "Spread%",
    "OptVol", "Entry", "Why",
]
REJECT_COLS = [
    "Date", "Time", "Symbol", "Bias", "Expiry", "Strike", "Score", "Action",
    "Why", "Entry", "SL", "T1", "Status", "ExitTime", "Exit", "Gross_Pct",
]


def read_csv_rows(path: str) -> list:
    if not os.path.exists(path):
        return []
    with open(path, newline="", encoding="utf-8") as f:
        return list(csv.DictReader(f))


def write_csv_rows(path: str, cols: list, rows: list):
    tmp = path + ".tmp"
    with open(tmp, "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=cols, extrasaction="ignore")
        w.writeheader()
        w.writerows(rows)
    os.replace(tmp, path)


def expiry_disp_to_ymd(exp_disp: str) -> str:
    try:
        return datetime.strptime(exp_disp, "%d-%b-%Y").strftime("%Y-%m-%d")
    except ValueError:
        return exp_disp


def update_open_trades(master_stocks: dict, now: datetime):
    """Check open paper trades for SL, +20% Breakeven Trail, T1, or 15:10 TIME exit."""
    trades = read_csv_rows(TRADES_FILE)
    if not trades:
        return
    chains = {}
    changed = False
    for t in trades:
        # Backfill new BE columns cleanly for legacy paper_trades.csv rows
        entry = to_float(t.get("Entry"))
        if not t.get("BE_Px") and entry > 0 and BE_TRIGGER_PCT > 0:
            t["BE_Px"] = round_tick(entry * (1.0 + BE_TRIGGER_PCT))
        if not t.get("BE_Armed"):
            t["BE_Armed"] = "NO"

        if t["Status"] != "OPEN":
            continue
        if t["Date"] != now.strftime("%Y-%m-%d"):
            t["Status"] = "UNTRACKED"
            changed = True
            continue
        info = master_stocks.get(t["Symbol"])
        if not info:
            continue
        exp_ymd = expiry_disp_to_ymd(t["Expiry"])
        key = (info["eq_key"], exp_ymd)
        if key not in chains:
            chains[key] = fetch_option_chain_rows(info["eq_key"], exp_ymd)
            time.sleep(REQUEST_DELAY_SEC)
        bid = strike_quote(chains[key], to_float(t["Strike"]), t["Bias"], info["lot_size"])["bid"]
        if bid <= 0:
            print(f"[Warn] Open trade {t['Symbol']}: no bid, check manually")
            continue

        be_armed = str(t.get("BE_Armed", "NO")).upper() == "YES"
        active_sl = entry if be_armed else to_float(t["SL"])
        t1_px = to_float(t["T1"])
        be_px = to_float(t.get("BE_Px")) or (round_tick(entry * (1.0 + BE_TRIGGER_PCT)) if BE_TRIGGER_PCT > 0 else 0.0)

        if bid <= active_sl:
            status = "BE_SL" if be_armed else "SL"
        elif bid >= t1_px:
            status = "T1"
        elif (now.hour, now.minute) >= SQUARE_OFF_HHMM:
            status = "TIME"
        else:
            # Arm Breakeven Trail once live Bid reaches +20% above entry
            if BE_TRIGGER_PCT > 0 and not be_armed and be_px > 0 and bid >= be_px:
                t["BE_Armed"] = "YES"
                t["BE_Px"] = be_px
                changed = True
                trail_msg = (
                    f"F&O TRAIL [BE ARMED] {t['Symbol']} {t['Strike']} {t['Bias']} | "
                    f"Bid {bid:.2f} hit +{int(BE_TRIGGER_PCT*100)}% ({be_px:.2f}) -> Move SL to Cost ({entry:.2f})"
                )
                print(trail_msg)
                trail_sms = f"BE TRAIL {t['Symbol']} {t['Strike']}{t['Bias']}: Bid {bid:.2f} (+20%). Move SL to {entry:.2f}"
                send_alerts(f"F&O TRAIL [BE ARMED] {t['Symbol']} {t['Strike']} {t['Bias']}", trail_msg, sms_text=trail_sms, event="TRAIL")
            continue

        exit_fill = t1_px if status == "T1" else bid
        qty = to_int(t["LotSize"]) * to_int(t["Lots"])
        charges = FLAT_CHARGES_RS + (entry + exit_fill) * qty * TURNOVER_CHARGES_PCT / 100.0
        t.update({
            "Status": status,
            "ExitTime": now.strftime("%H:%M"),
            "Exit": exit_fill,
            "Net_Rs": round((exit_fill - entry) * qty - charges, 2),
        })
        changed = True
        msg = f"F&O EXIT [{status}] {t['Symbol']} {t['Strike']} {t['Bias']} @ {exit_fill:.2f} | Net Rs {t['Net_Rs']:+.2f}"
        print(msg)
        send_alerts(f"F&O EXIT [{status}] {t['Symbol']} {t['Strike']} {t['Bias']}", msg, sms_text=msg, event="EXIT")
    if changed:
        write_csv_rows(TRADES_FILE, TRADE_COLS, trades)


def update_rejects(master_stocks: dict, now: datetime):
    rejects = read_csv_rows(REJECTS_FILE)
    if not rejects:
        return
    chains = {}
    changed = False
    for t in rejects:
        if t["Status"] != "OPEN":
            continue
        if t["Date"] != now.strftime("%Y-%m-%d"):
            t["Status"] = "UNTRACKED"
            changed = True
            continue
        info = master_stocks.get(t["Symbol"])
        if not info:
            continue
        exp_ymd = expiry_disp_to_ymd(t["Expiry"])
        key = (info["eq_key"], exp_ymd)
        if key not in chains:
            chains[key] = fetch_option_chain_rows(info["eq_key"], exp_ymd)
            time.sleep(REQUEST_DELAY_SEC)
        bid = strike_quote(chains[key], to_float(t["Strike"]), t["Bias"], info["lot_size"])["bid"]
        if bid <= 0:
            continue
        if bid <= to_float(t["SL"]):
            status = "SL"
        elif bid >= to_float(t["T1"]):
            status, bid = "T1", to_float(t["T1"])
        elif (now.hour, now.minute) >= SQUARE_OFF_HHMM:
            status = "TIME"
        else:
            continue
        entry = to_float(t["Entry"])
        t.update({
            "Status": status,
            "ExitTime": now.strftime("%H:%M"),
            "Exit": bid,
            "Gross_Pct": round((bid - entry) / entry * 100.0, 2) if entry > 0 else 0.0,
        })
        changed = True
    if changed:
        write_csv_rows(REJECTS_FILE, REJECT_COLS, rejects)


def apply_risk_rules(results: list, master_stocks: dict, now: datetime, log_paper: bool = True):
    trades = read_csv_rows(TRADES_FILE)
    today = now.strftime("%Y-%m-%d")
    for r in sorted(results, key=lambda x: -x["Score"]):
        if r["Action"] not in ("BUY NOW", "BUY (CHK IV)"):
            continue
        todays = [t for t in trades if t["Date"] == today]
        realised = sum(to_float(t["Net_Rs"]) for t in todays)
        open_risk = sum(
            0.0 if str(t.get("BE_Armed", "NO")).upper() == "YES"
            else max(0.0, (to_float(t["Entry"]) - to_float(t["SL"])) * to_int(t["LotSize"]) * to_int(t["Lots"]))
            for t in todays if t["Status"] == "OPEN"
        )
        lot = (master_stocks.get(r["Symbol"]) or {}).get("lot_size", 0)
        per_lot = (r["Entry"] - r["SL"]) * lot
        lots = max(1, int(MAX_RISK_PER_TRADE // per_lot)) if (MAX_RISK_PER_TRADE > 0 and per_lot > 0) else 1

        pe_today = sum(1 for t in todays if t.get("Bias") == "PE")
        if any(t["Symbol"] == r["Symbol"] for t in todays):
            r["Action"] = "ALREADY TAKEN"
        elif MAX_TRADES_PER_DAY > 0 and len(todays) >= MAX_TRADES_PER_DAY:
            r["Action"] = "DAY LIMIT"
        elif r["Bias"] == "PE" and PE_QUALITY_ONLY and PE_MAX_TRADES_PER_DAY > 0 and pe_today >= PE_MAX_TRADES_PER_DAY:
            r["Action"] = "PE DAY LIMIT"
        elif lot <= 0:
            r["Action"] = "NO LOT SIZE"
        elif MAX_DAILY_LOSS > 0 and (-realised + open_risk + lots * per_lot > MAX_DAILY_LOSS):
            r["Action"] = "DAY LOSS LIMIT"
        else:
            r.update({"Lots": lots, "LotSize": lot, "Risk_Rs": lots * per_lot})
            if log_paper:
                trades.append({
                    "Date": today,
                    "Time": now.strftime("%H:%M"),
                    "Symbol": r["Symbol"],
                    "Bias": r["Bias"],
                    "Expiry": r["Expiry"],
                    "Strike": r["Strike"],
                    "LotSize": lot,
                    "Lots": lots,
                    "Entry": r["Entry"],
                    "SL": r["SL"],
                    "BE_Px": r["BE_Px"],
                    "BE_Armed": "NO",
                    "T1": r["T1"],
                    "Status": "OPEN",
                    "ExitTime": "",
                    "Exit": "",
                    "Net_Rs": "",
                })
                write_csv_rows(TRADES_FILE, TRADE_COLS, trades)


def log_signals(results: list, now: datetime):
    new = not os.path.exists(SIGNALS_FILE)
    with open(SIGNALS_FILE, "a", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=SIGNAL_COLS, extrasaction="ignore")
        if new:
            w.writeheader()
        for r in results:
            w.writerow({**r, "Date": now.strftime("%Y-%m-%d"), "Time": now.strftime("%H:%M")})


def add_rejects(results: list, now: datetime):
    rejects = read_csv_rows(REJECTS_FILE)
    today = now.strftime("%Y-%m-%d")
    seen = {(t["Symbol"], t["Bias"]) for t in rejects if t["Date"] == today}
    for r in results:
        if r["Action"] in ("BUY NOW", "BUY (CHK IV)", "ALREADY TAKEN"):
            continue
        if r["Entry"] <= 0 or (r["Symbol"], r["Bias"]) in seen:
            continue
        rejects.append({
            **r,
            "Date": today,
            "Time": now.strftime("%H:%M"),
            "Why": r["Why"] or r["Action"],
            "Status": "OPEN",
            "ExitTime": "",
            "Exit": "",
            "Gross_Pct": "",
        })
    write_csv_rows(REJECTS_FILE, REJECT_COLS, rejects)


def run_report(send_tg: bool = True):
    trades = read_csv_rows(TRADES_FILE)
    rejects = read_csv_rows(REJECTS_FILE)
    closed = [t for t in trades if t["Status"] in ("SL", "BE_SL", "T1", "TIME")]
    open_t = [t for t in trades if t["Status"] == "OPEN"]
    wins = [t for t in closed if to_float(t["Net_Rs"]) > 0]
    net_rs = sum(to_float(t["Net_Rs"]) for t in closed)
    wr = (len(wins) / len(closed) * 100.0) if closed else 0.0

    t1_c = sum(1 for t in closed if t["Status"] == "T1")
    be_c = sum(1 for t in closed if t["Status"] == "BE_SL")
    sl_c = sum(1 for t in closed if t["Status"] == "SL")
    tm_c = sum(1 for t in closed if t["Status"] == "TIME")

    rej_closed = [r for r in rejects if r["Status"] in ("SL", "T1", "TIME")]
    rej_t1 = [r for r in rej_closed if r["Status"] == "T1"]
    pe_paper = [r for r in rej_closed if r.get("Action") == "PE PAPER"]
    pe_t1 = [r for r in pe_paper if r["Status"] == "T1"]

    ce_cl = [t for t in closed if t.get("Bias") == "CE"]
    pe_cl = [t for t in closed if t.get("Bias") == "PE"]
    ce_net = sum(to_float(t["Net_Rs"]) for t in ce_cl)
    pe_net = sum(to_float(t["Net_Rs"]) for t in pe_cl)
    ce_wr = (sum(1 for t in ce_cl if to_float(t["Net_Rs"]) > 0) / len(ce_cl) * 100.0) if ce_cl else 0.0
    pe_wr = (sum(1 for t in pe_cl if to_float(t["Net_Rs"]) > 0) / len(pe_cl) * 100.0) if pe_cl else 0.0

    mode_lbl = "CE-ONLY" if CE_ONLY_LIVE else ("CE+QualityPE" if PE_QUALITY_ONLY else "CE+PE")
    lines = [
        f"NSE F&O v4.3 PAPER REPORT ({mode_lbl} | BE+20%) — {now_ist().strftime('%d-%b %H:%M IST')}",
        f"Closed: {len(closed)} (T1:{t1_c} BE:{be_c} SL:{sl_c} TM:{tm_c}) | Open: {len(open_t)}",
        f"Wins: {len(wins)} ({wr:.1f}%) | Net P&L: Rs {net_rs:+.2f}",
        f"Split -> CE: {len(ce_cl)} ({ce_wr:.0f}%W, Rs {ce_net:+.0f}) | PE: {len(pe_cl)} ({pe_wr:.0f}%W, Rs {pe_net:+.0f})",
        f"PE Paper Tracked: {len(pe_paper)} closed ({len(pe_t1)} T1) | All Rejects: {len(rej_closed)} ({len(rej_t1)} T1)",
    ]
    if open_t:
        lines.append(
            "Open now: " + ", ".join(
                f"{t['Symbol']} {t['Strike']}{t['Bias']}@{t['Entry']}{'[BE]' if str(t.get('BE_Armed','')).upper()=='YES' else ''}"
                for t in open_t
            )
        )
    report = "\n".join(lines)
    print("\n" + report)
    if send_tg:
        send_alerts(f"NSE F&O v4.3 Report ({now_ist().strftime('%d-%b')})", report, event="REPORT")


def run_test_telegram():
    now = now_ist()
    ts = now.strftime("%d-%b-%Y %H:%M:%S IST")
    nifty_msg = "Upstox token check failed"
    try:
        qmap = fetch_full_quotes_batch([NIFTY_INDEX_KEY])
        ninfo = parse_nifty_status(qmap)
        if ninfo:
            nifty_msg = f"Upstox API OK | Nifty 50: {ninfo['spot']} ({ninfo['chg_pct']:+.2f}%)"
        else:
            nifty_msg = "Upstox API responded, Nifty quote empty"
    except Exception as exc:
        nifty_msg = f"Upstox ERROR: {exc}"
        print(f"[Error] {nifty_msg}")

    mode_tag = "CE-Only" if CE_ONLY_LIVE else ("CE+QualityPE" if PE_QUALITY_ONLY else "CE+PE")
    pe_note = f" | PE: Sc>={PE_MIN_SCORE}, IV<={int(PE_MAX_BUY_IV)}%, Turn>={int(PE_MIN_TURNOVER_CR)}Cr, BearNifty" if (not CE_ONLY_LIVE and PE_QUALITY_ONLY) else ""
    cfg_lbl = f"Rules: {mode_tag} | CE IV<={int(MAX_BUY_IV)}%{pe_note} | SL -20% / T1 +30% / BE +20%"
    msg = f"NSE F&O v4.3 CLOUD TEST ({ts})\n{nifty_msg}\n{cfg_lbl}"
    sms_msg = f"F&O v4.3 TEST ({now.strftime('%H:%M')} IST): {nifty_msg} | {mode_tag} BE+20%"
    print(msg)
    status = send_alerts("NSE F&O v4.3 Cloud Test", msg, sms_text=sms_msg, event="TEST")
    lbl = lambda v: "OK" if v is True else ("FAILED" if v is False else "Not Configured")
    print(f"Channel Status -> Telegram: {lbl(status['telegram'])} | Email: {lbl(status['email'])} | SMS: {lbl(status['sms'])}")
    if not status["telegram"]:
        raise RuntimeError("Telegram test message failed. Check TELEGRAM_BOT_TOKEN & TELEGRAM_CHAT_ID.")
    if status["email"] is False:
        raise RuntimeError("Email test failed. Check BREVO_API_KEY / GMAIL credentials & ALERT_EMAIL.")
    if status["sms"] is False:
        raise RuntimeError("SMSGate test failed. Check SMSGATE_USER, SMSGATE_PASS, ALERT_PHONE & keep Cloud Server ON.")
    if "ERROR" in nifty_msg:
        raise RuntimeError(nifty_msg)


def run_once(expiry_mode: str = "auto", test_scan: bool = False):
    now = now_ist()
    ts = now.strftime("%H:%M:%S IST")

    # Skip weekends & NSE holidays on normal automated scans
    if not test_scan:
        if now.weekday() >= 5:
            print(f"[{ts}] Weekend — skipping NSE scan.")
            return
        holiday = check_nse_holiday(now)
        if holiday:
            print(f"[{ts}] NSE Holiday ({holiday}) — skipping scan.")
            return
        if not ((9, 15) <= (now.hour, now.minute) <= (15, 30)):
            print(f"[{ts}] Outside NSE market hours (09:15-15:30 IST) — skipping scan.")
            return

    in_window = is_within_trade_window(now, force=test_scan)
    prev_stocks, elapsed = load_prev_state()

    if prev_stocks:
        state_msg = f"2-Scan STICKY ({len(prev_stocks)} anchor(s) active)"
    else:
        state_msg = "Scan 1/2 baseline"

    win_msg = "TEST OVERRIDE" if test_scan else ("OPEN" if in_window else "LOCKED (outside 09:35-14:15)")
    mode_tag = "CE-ONLY" if CE_ONLY_LIVE else ("CE+QualityPE" if PE_QUALITY_ONLY else "CE+PE")
    mode_msg = f"{mode_tag} | CE:Sc>={BUY_MIN_SCORE}/IV<={int(MAX_BUY_IV)}% | PE:Sc>={PE_MIN_SCORE}/IV<={int(PE_MAX_BUY_IV)}%/Turn>={int(PE_MIN_TURNOVER_CR)}Cr | BE+20%"
    print(f"\n[{ts}] {state_msg} | Window: {win_msg} | {mode_msg}")

    master = load_fno_master(now)
    master_stocks = master.get("stocks") or {}
    if not master_stocks:
        print("[Error] Upstox F&O master is empty.")
        return

    if not test_scan:
        update_open_trades(master_stocks, now)
        update_rejects(master_stocks, now)

    banned_syms = fetch_fno_ban_list()
    ban_ok = banned_syms is not None
    if ban_ok:
        print(f"F&O Ban List loaded ({len(banned_syms)} stocks).")
    else:
        banned_syms = set()
        print("[Warn] NSE F&O ban list unreachable (will warn on alerts).")

    # Fetch Nifty 50 + all F&O cash equity quotes in 2-3 batched Upstox calls
    all_keys = [NIFTY_INDEX_KEY] + [info["eq_key"] for info in master_stocks.values()]
    quotes_map = fetch_full_quotes_batch(all_keys)

    nifty_info = parse_nifty_status(quotes_map)
    if nifty_info is None:
        print("[Warn] Nifty 50 quote unavailable: buy signals blocked.")

    movers = get_liquid_fno_movers(master_stocks, quotes_map, banned_syms)
    if not movers:
        print("No F&O movers above threshold right now.")
        return

    if nifty_info is None:
        nifty_txt = "N/A"
    else:
        bias_flag = nifty_info["regime"] if ENFORCE_NIFTY_BIAS else f"{nifty_info['regime']} [filter OFF]"
        nifty_txt = f"{nifty_info['chg_pct']:+.2f}% (Opn:{nifty_info['open_chg_pct']:+.2f}% -> {bias_flag})"
    print(f"Nifty: {nifty_txt}")
    print(f"Scanning Upstox Option Chains for all {len(movers)} active F&O movers...")

    results = []
    exp_header = ""
    for idx, row in enumerate(movers, 1):
        exp_ymd, exp_disp, exp_note = select_expiry(row["Expiries"], expiry_mode, now)
        if not exp_header:
            exp_header = f"{exp_disp} ({exp_note})"
            print(f"Expiry: {exp_header}")
        direction = "CE" if row["Spot_Chg%"] > 0 else "PE"
        oc = parse_option_chain(row["EqKey"], exp_ymd, row["Spot"], direction, row["LotSize"])
        if oc:
            scored = score_and_build_order(row, oc, nifty_info, prev_stocks, in_window, exp_disp)
            if scored and scored["Score"] >= MIN_SCORE_TO_SHOW:
                results.append(scored)
        if idx % 5 == 0:
            print(f"  ...checked {idx}/{len(movers)}")
        time.sleep(REQUEST_DELAY_SEC)

    if not results:
        print("No high-conviction setups right now.")
        return

    if not test_scan:
        save_current_state(prev_stocks, results)

    if not ban_ok and BLOCK_IF_BAN_LIST_FAILS:
        for r in results:
            if r["Action"] != "SKIP":
                r["Action"] = "DATA FAIL"

    apply_risk_rules(results, master_stocks, now, log_paper=(not test_scan and in_window))
    if not test_scan and in_window:
        log_signals(results, now)
        add_rejects(results, now)

    action_rank = {
        "BUY NOW": 0,
        "BUY (CHK IV)": 1,
        "PE PAPER": 2,
        "PE NEED BEAR": 3,
        "WATCH 1/2": 4,
        "HOLD/FLAT": 4,
        "OUT OF TIME": 5,
        "SKIP HIGH IV": 6,
        "AGAINST NIFTY": 7,
        "ILLIQUID": 8,
        "SKIP": 9,
    }
    results.sort(key=lambda r: (action_rank.get(r["Action"], 10), -r["Score"]))

    ce_list = [r for r in results if r["Bias"] == "CE"]
    pe_list = [r for r in results if r["Bias"] == "PE"]

    print_mobile_cards("BULLISH (CE) — LIVE ALERTS ACTIVE", ce_list)
    pe_hdr = "BEARISH (PE) — SILENT PAPER TRACKING ONLY" if CE_ONLY_LIVE else ("BEARISH (PE) — QUALITY-ONLY LIVE ALERTS ACTIVE" if PE_QUALITY_ONLY else "BEARISH (PE) — LIVE ALERTS ACTIVE")
    print_mobile_cards(pe_hdr, pe_list)

    buy_alerts = [r for r in results if r["Action"] in ("BUY NOW", "BUY (CHK IV)")]
    if buy_alerts and not test_scan:
        ban_warn = "\nNote: NSE Ban list unreachable - verify symbol is not in F&O Ban." if not ban_ok else ""
        tg_lines = [f"F&O ALERT ({ts}) | Exp: {exp_header} | Nifty: {nifty_txt}{ban_warn}"]
        print("\n*** CONFIRMED BUY TRIGGERS ***")
        for r in buy_alerts:
            be_str = f" | BE@+20%: {r['BE_Px']:.2f}" if r.get("BE_Px") else ""
            iv_cap_lbl = int(PE_MAX_BUY_IV) if (r["Bias"] == "PE" and PE_QUALITY_ONLY) else int(MAX_BUY_IV)
            iv_warn = f" (Verify IV<={iv_cap_lbl}%!)" if r["Action"] == "BUY (CHK IV)" else ""
            side_badge = " [QUALITY PE]" if (r["Bias"] == "PE" and PE_QUALITY_ONLY) else ""
            line = (
                f"[{r['Action']}]{side_badge} {r['Symbol']} {r['Play']} ({r['Expiry']}) | Nft:{r['NiftyAlign']}{iv_warn}\n"
                f"Qty: {r['Lots']} x {r['LotSize']} | Limit: {r['Entry']:.2f} | OptSL: {r['SL']:.2f}{be_str}\n"
                f"T1(+30%): {r['T1']:.2f} | T2(+40%): {r['T2']:.2f} | SpotRef: {r['SpotSL']:.2f}\n"
                f"IV:{r['IV%']}% | Spr:{r['Spread%']}% | Sc:{r['Score']}"
            )
            print(line)
            tg_lines.append(line)
        sms_parts = []
        for r in buy_alerts:
            exp_short = r["Expiry"][:6].replace("-", "")
            sms_parts.append(
                f"BUY {r['Symbol']} {r['Play']}({exp_short}) Q:{r['Lots']}x{r['LotSize']} "
                f"Lim:{r['Entry']:.2f} SL:{r['SL']:.2f} BE:{r['BE_Px']:.2f} T1:{r['T1']:.2f} IV:{r['IV%']}%"
            )
        syms_subj = ", ".join(f"{r['Symbol']} {r['Play']}" for r in buy_alerts)
        send_alerts(
            subject=f"F&O BUY ALERT: {syms_subj}",
            message="\n\n".join(tg_lines),
            sms_text=" | ".join(sms_parts),
            event="BUY",
        )


def wait_and_monitor(mins: int):
    next_scan = time.time() + mins * 60
    tick = 0
    while time.time() < next_scan:
        time.sleep(max(1.0, min(EXIT_CHECK_MINS * 60, next_scan - time.time())))
        tick += 1
        if time.time() >= next_scan:
            break
        now = now_ist()
        if not (9, 15) <= (now.hour, now.minute) <= (15, 30):
            continue
        has_trades = any(t["Status"] == "OPEN" for t in read_csv_rows(TRADES_FILE))
        check_rejects = (tick * EXIT_CHECK_MINS) % REJECT_CHECK_MINS == 0 and any(
            t["Status"] == "OPEN" for t in read_csv_rows(REJECTS_FILE)
        )
        if not (has_trades or check_rejects):
            continue
        try:
            master_stocks = load_fno_master(now).get("stocks") or {}
            if has_trades:
                update_open_trades(master_stocks, now)
            if check_rejects:
                update_rejects(master_stocks, now)
        except Exception as exc:
            print(f"[Warn] Exit check failed: {exc}")


def loop_mode(expiry_mode: str, mins: int):
    while True:
        try:
            run_once(expiry_mode)
        except KeyboardInterrupt:
            print("\nStopped by user.")
            break
        except Exception as exc:
            print(f"\n[Warn] Scan error ({exc}). Retrying next cycle...")
        print(f"\nNext scan in {mins} mins...")
        try:
            wait_and_monitor(mins)
        except KeyboardInterrupt:
            print("\nStopped by user.")
            break


def main():
    parser = argparse.ArgumentParser(description="NSE F&O Scanner v4.3 (Upstox Analytics API — 5-Yr Grid Optimized)")
    parser.add_argument("--once", action="store_true", help="Run a single cloud scan (respects market hours & holidays)")
    parser.add_argument("--test-telegram", action="store_true", help="Verify Upstox token & Telegram alert")
    parser.add_argument("--test-scan", action="store_true", help="Run one live scan ignoring market-hour/holiday lock")
    parser.add_argument("--report", action="store_true", help="Print & Telegram paper-trade performance report")
    parser.add_argument("--expiry", choices=["auto", "current"], default="auto", help="Expiry selection mode")
    args = parser.parse_args()

    if args.test_telegram:
        run_test_telegram()
        return
    if args.report:
        run_report(send_tg=True)
        return
    if args.test_scan:
        run_once(args.expiry, test_scan=True)
        return
    if args.once:
        run_once(args.expiry, test_scan=False)
        return

    print("=" * 48)
    print("  NSE F&O SCANNER v4.3 (UPSTOX ANALYTICS API)")
    print(f"  Mode: {'CE-ONLY' if CE_ONLY_LIVE else ('CE+QualityPE' if PE_QUALITY_ONLY else 'CE+PE')} | CE IV<={int(MAX_BUY_IV)}% | PE IV<={int(PE_MAX_BUY_IV)}% | BE+20%")
    print("=" * 48)
    print("[1] Single Scan (Auto Expiry)")
    print("[2] Live Auto-Scan 10m (Auto Expiry)")
    print("[3] Test Scan Now (Ignore Market Hours)")
    print("[4] Paper-Trade Report")
    print("=" * 48)

    choice = input("Choose 1-4 [Enter = 1]: ").strip() or "1"
    if choice == "2":
        loop_mode("auto", 10)
    elif choice == "3":
        run_once("auto", test_scan=True)
    elif choice == "4":
        run_report(send_tg=True)
    else:
        run_once("auto", test_scan=False)


if __name__ == "__main__":
    main()
