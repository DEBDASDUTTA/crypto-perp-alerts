"""Delta Exchange India Multi-Coin Perpetual Futures Scanner (High-Prob v3.4 — Non-Stop Alerts | 6_SCALE50_0.8R_2R).

Runs continuously 24/7 WITHOUT stopping or blocking other coins — fires every high-probability
ENTRY / SL / TP1 / TP2 signal so you can manually choose which 1 trade to take yourself:
  - Non-Stop Mode     : MAX_OPEN_TRADES = 0, MAX_TRADES_PER_DAY = 0, MAX_DAILY_LOSS_PCT = 0.0
                        (only skips duplicate alerts on the exact same coin while its own signal is still active)
  - Sizing Reference  : 50% of REFERENCE_WALLET_USD ($500 -> $250 margin) @ 10x isolated ($2,500 notional)
  - Entry             : Immediate Taker Market on confirmed 2-scan strict breakouts (Score >= 80, spread <= 0.12%)
  - Adjusted SL Band  : 1.00% <= Natural SL <= 1.80% (keeps 50% @ 10x risk ~5.9%-9.9%, far ahead of ~9.5% liq)
  - Targets (SCALE50) :
      * TP1 (+0.8R): Book 50% of contracts & move SL on remaining 50% to Entry (0.00R)
      * TP2 (+2.0R): Close remaining 50% runner (or auto time-exit at 8 hours)
  - Universe          : BTCUSD, ETHUSD, SOLUSD, XRPUSD + Top 35 liquid crypto altcoins inside Top 50
                        (excludes DOGEUSD & RWA/stock/ETF/metal/oil proxies)
  - Fees              : Delta Exchange India standard futures taker 0.05% + 18% GST = 0.059%/side
  - Multi-Channel     : Telegram + Brevo Email (+ Gmail SMTP fallback) + SMSGate SMS

Zero external dependencies — runs on GitHub Actions, Linux VPS, Windows, and Pydroid 3.
"""
import argparse
import base64
import csv
import json
import math
import os
import smtplib
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from datetime import datetime, timedelta, timezone
from email.message import EmailMessage

# ================= CONFIGURATION =================
BASE_URL                = "https://api.india.delta.exchange"  # Live public API (read-only)

# Universe: Scan Top 30-35 pure liquid crypto altcoins (never dip past Top 50 raw pool)
TOP_N_RAW_LIQUID_POOL   = 50        # Inspect at most top 50 liquid perps by 24h turnover
MAX_ALT_CANDIDATES      = 35        # Stop once 35 pure liquid crypto alts are selected
MIN_TURNOVER_USD        = 500_000   # Minimum 24h USD turnover
MIN_OI_USD              = 100_000   # Minimum Open Interest (USD)
MIN_ABS_MOVE_PCT        = 1.0       # Minimum % move from 00:00 UTC Open to inspect
MAX_CHASE_MOVE_PCT      = 8.0       # Skip trigger if coin already moved > 8.0% from UTC Open
MIN_SCORE_TO_SHOW       = 65        # Minimum score (out of 100) to display
ENTRY_MIN_SCORE         = 80        # Proven strict threshold — do NOT loosen

# Universe Exclusions (BTCUSD is ALWAYS fetched as benchmark even when skipped for entries)
SKIP_NON_CRYPTO_RWAS    = True
RWA_SYMBOLS             = {
    "PAXGUSD", "XAUTUSD", "SLVONUSD", "GLDUSD", "SLVUSD",
    "OILUSD", "USOILUSD", "WTIUSD", "BRENTUSD",
    "SNDKBUSD", "ANTBUSD", "MSTRBUSD", "NVDABUSD", "TQQQBUSD", "SOXLBUSD", "MUBUSD",
    "TSLABUSD", "AAPLBUSD", "SPYBUSD", "QQQBUSD", "MSFTBUSD", "GOOGLBUSD",
    "AMZNBUSD", "METABUSD", "COINBUSD", "AMDBUSD", "PLTRBUSD", "HOODBUSD",
    "NVDAXUSD", "AAPLXUSD", "TSLAXUSD", "SPYXUSD", "QQQXUSD",
    "MSFTXUSD", "GOOGLXUSD", "AMZNXUSD", "METAXUSD", "COINXUSD",
}
RWA_DESC_KEYWORDS       = (
    "gold", "silver", "crude", "oil", "commodity", "tokenized stock",
    "equity", "etf", "nasdaq", "s&p 500", "nvidia", "microstrategy",
    "tesla", "apple", "micron", "sandisk", "rwa",
)
SKIP_MAJORS             = False     # BTCUSD, ETHUSD, SOLUSD, XRPUSD INCLUDED as requested
MAJOR_SYMBOLS           = {"BTCUSD", "ETHUSD", "SOLUSD", "XRPUSD"}
SKIP_EXTRA_SYMBOLS      = {"DOGEUSD"}  # Excluded (worst historical win% & drag)

# BTC Intraday Market Bias & 15m Shock Guard
ENFORCE_BTC_BIAS        = True      # Block counter-trend alt trades when BTC trends from UTC Open
BTC_BIAS_PCT            = 0.80      # >= +0.80%: LONG only | <= -0.80%: SHORT only | inside: Both
ENFORCE_BTC_SHOCK       = True      # Pause altcoin longs on sharp BTC 15m dump (and shorts on pump)
BTC_SHOCK_1BAR_PCT      = 0.60      # Single 15m BTC candle shock threshold (%)
BTC_SHOCK_2BAR_PCT      = 0.90      # 2-bar cumulative 15m BTC shock threshold (%)

# Multi-Timeframe Structure (4H Primary + 1H Recent) & Runway
ENFORCE_HTF_ALIGN       = True      # Require 1H trend alignment & no full 4H+1H opposition
ENFORCE_HTF_RUNWAY      = True      # Block entries slamming straight into PDH/PDL or 4H/1H walls
MIN_HTF_RUNWAY_PCT      = 1.00      # Minimum % distance to nearest major HTF wall
MIN_HTF_RUNWAY_R        = 0.90      # Wall should be at least 0.90R away from entry

# Chop, Wick Rejection & Derivatives Guards (Entry tuned for 5.0x notional)
ENFORCE_CHOP_GATE       = True      # Block breakout triggers in choppy sideways ranges
MAX_CHOP_INDEX          = 61.8      # 15m CHOP(14) > 61.8 = choppy/sideways
ENFORCE_WICK_GUARD      = True      # Reject heavy reversal wicks on latest closed/live 15m bar
MAX_REJ_WICK_RATIO      = 0.48      # Rejection wick > 48% of candle range blocks entry
REQUIRE_BOS             = False     # 6_SCALE50_0.8R_2R uses strict score/structure
MAX_SPREAD_PCT          = 0.12      # Tightened from 0.15% -> 0.12% to protect 5x notional market fills
MAX_CROWDED_FUNDING     = 0.05      # Block LONG if funding > +0.05%/8h (or SHORT if < -0.05%)
MAX_EXTREME_BASIS_PCT   = 0.35      # Penalize/warn if Mark vs Spot basis > 0.35% against value
MAX_VWAP_ATR_DIST       = 2.8       # Block entry if price > 2.8 ATR extended from UTC VWAP

# 2-Scan Confirmation Settings (kept STRICT — loosening degraded PF across all tests)
MIN_CONFIRM_MINS        = 3.0       # Wait at least 3 mins between Scan 1 & Scan 2
MAX_CONFIRM_MINS        = 45.0      # Previous scan expires after 45 mins
MIN_CONFIRM_PRICE_PCT   = 0.25      # Price must extend >= 0.25% in trade direction on Scan 2
MIN_CONFIRM_OI_CHG_PCT  = -0.50     # OI must not collapse (> -0.50%) between Scan 1 & Scan 2

# Optional High-Liquidity Session Filter (IST) — False = 24/7 scanning
ENFORCE_SESSION_WINDOW  = False
SESSION_START_HHMM      = (13, 30)  # 01:30 PM IST (London open)
SESSION_END_HHMM        = (23, 30)  # 11:30 PM IST (NY active hours)

# Optional SMS Quiet Hours (IST) — True pauses SMS overnight while Telegram & Email stay 24/7
SMS_QUIET_HOURS_ENABLED = False
SMS_QUIET_START_HHMM    = (23, 30)  # 11:30 PM IST
SMS_QUIET_END_HHMM      = (7, 0)    # 07:00 AM IST

# ================= ADJUSTED SL & 6_SCALE50_0.8R_2R EXITS (FOR 50% @ 10x) =================
CANDLE_RESOLUTION       = "15m"
ATR_PERIOD              = 14
CHOP_PERIOD             = 14
SL_ATR_MULT             = 1.5       # Fallback SL distance if no clean 15m swing in bounds
SWING_SL_ATR_BUFFER     = 0.30      # Extra ATR buffer beyond 15m swing low/high
MIN_SL_PCT              = 1.00      # Floor: skip natural SL < 1.00% (prevents fee-drag bleed)
SKIP_SUB_MIN_SL         = True
MAX_SL_PCT              = 1.80      # Ceiling adjusted for 50% @ 10x: caps full SL <= ~9.9% of wallet
SKIP_WIDE_SL            = True      # True = skip wild coins (> 1.80% SL) instead of clamping stops too tight

SCALE_OUT_PCT           = 0.50      # Book 50% of contracts at T1 (+0.8R)
T1_PARTIAL_RR           = 0.8       # Partial target + BE trigger = +0.8R (+0.80% to +1.44% move)
T2_RUNNER_RR            = 2.0       # Runner target for remaining 50% = +2.0R (+2.00% to +3.60% move)
BREAKEVEN_LOCK_R        = 0.00      # Slide remaining SL to exact Entry (0.00R) once T1 hits
MAX_HOLD_HOURS          = 8.0       # Auto time-exit after 8 hours

# Execution & Fee Model (Delta Exchange India 2026 standard futures rates)
# Immediate Taker Market execution ONLY — passive maker limits lost money on every variant
TAKER_FEE_PCT           = 0.05      # 0.05% per side on notional
INCLUDE_GST             = True      # +18% GST on trading fees => 0.059% per side (0.118% round-trip)

# ================= WALLET SIZING & NON-STOP ALERT SETTINGS =================
STARTING_BALANCE_USD    = 500.0     # Reference wallet balance for 50% @ 10x sizing (update as your balance changes)
USE_FIXED_REF_WALLET    = True      # True = size every alert off STARTING_BALANCE_USD (clean for manual 1-trade picking)
MARGIN_ALLOC_PCT        = 0.50      # 50% of wallet as isolated margin ($250 on $500)
LEVERAGE                = 10        # 10x isolated leverage => Notional = 5.0x wallet ($2,500 on $500)
MAX_OPEN_TRADES         = 0         # 0 = UNLIMITED (never block other coins while a paper signal is active)
MAX_TRADES_PER_DAY      = 0         # 0 = UNLIMITED (never stop alerts after N trades/day)
MAX_DAILY_LOSS_PCT      = 0.0       # 0.0 = OFF (never lock out alerts for the day)
EST_MAINT_MARGIN_PCT    = 0.50      # Approx maintenance margin % for isolated liquidation estimate
EXIT_CHECK_MINS         = 1         # Check open paper trade every 1 min (loop mode)
REJECT_CHECK_MINS       = 3         # Check rejected setups every 3 mins (loop mode)
REQUEST_DELAY_SEC       = 0.12      # Polite delay between candle calls

# Multi-Channel Alert Secrets — read from GitHub Secrets / Env Vars automatically.
# IMPORTANT: NEVER paste real tokens/keys directly into a PUBLIC GitHub repo!
TELEGRAM_BOT_TOKEN      = os.environ.get("TELEGRAM_BOT_TOKEN", "").strip()
TELEGRAM_CHAT_ID        = os.environ.get("TELEGRAM_CHAT_ID", "").strip()
BREVO_API_KEY           = os.environ.get("BREVO_API_KEY", "").strip()
BREVO_SENDER_EMAIL      = os.environ.get("BREVO_SENDER_EMAIL", "").strip()
ALERT_EMAIL             = os.environ.get("ALERT_EMAIL", "").strip()
GMAIL_USER              = os.environ.get("GMAIL_USER", "").strip()
GMAIL_APP_PASSWORD      = os.environ.get("GMAIL_APP_PASSWORD", "").strip()
SMSGATE_USER            = os.environ.get("SMSGATE_USER", "").strip()
SMSGATE_PASS            = os.environ.get("SMSGATE_PASS", "").strip()
ALERT_PHONE             = os.environ.get("ALERT_PHONE", "").strip()
SMSGATE_SIM             = os.environ.get("SMSGATE_SIM", "").strip()
# =================================================

IST = timezone(timedelta(hours=5, minutes=30))
UTC = timezone.utc


def eff_taker_fee_pct() -> float:
    return TAKER_FEE_PCT * 1.18 if INCLUDE_GST else TAKER_FEE_PCT


def now_ist() -> datetime:
    return datetime.now(IST)


def now_utc() -> datetime:
    return datetime.now(UTC)


def is_within_session(dt_ist: datetime) -> bool:
    if not ENFORCE_SESSION_WINDOW:
        return True
    cur = (dt_ist.hour, dt_ist.minute)
    if SESSION_START_HHMM <= SESSION_END_HHMM:
        return SESSION_START_HHMM <= cur <= SESSION_END_HHMM
    return cur >= SESSION_START_HHMM or cur <= SESSION_END_HHMM


def is_sms_quiet_hour(dt_ist: datetime) -> bool:
    if not SMS_QUIET_HOURS_ENABLED:
        return False
    cur = (dt_ist.hour, dt_ist.minute)
    if SMS_QUIET_START_HHMM <= SMS_QUIET_END_HHMM:
        return SMS_QUIET_START_HHMM <= cur <= SMS_QUIET_END_HHMM
    return cur >= SMS_QUIET_START_HHMM or cur <= SMS_QUIET_END_HHMM


def get_work_dir() -> str:
    """Use script folder if writable, else fallback to home folder."""
    try:
        base = os.path.dirname(os.path.abspath(__file__))
        os.makedirs(os.path.join(base, "delta_cache"), exist_ok=True)
        return base
    except Exception:
        fallback = os.path.join(os.path.expanduser("~"), "Crypto_Perp_Scanner_v3")
        os.makedirs(os.path.join(fallback, "delta_cache"), exist_ok=True)
        return fallback


# Isolated v3_2 files so older logs stay untouched
WORK_DIR     = get_work_dir()
CACHE_DIR    = os.path.join(WORK_DIR, "delta_cache")
STATE_FILE   = os.path.join(CACHE_DIR, "last_perp_scan_state_hp.json")
TRADES_FILE  = os.path.join(WORK_DIR, "crypto_paper_trades_hp.csv")
SIGNALS_FILE = os.path.join(WORK_DIR, "crypto_signals_log_hp.csv")
REJECTS_FILE = os.path.join(WORK_DIR, "crypto_rejected_tracking_hp.csv")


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


def round_to_tick(price: float, tick_size: float) -> float:
    if price <= 0:
        return 0.0
    if tick_size <= 0:
        return round(price, 6)
    steps = round(price / tick_size)
    rounded = steps * tick_size
    if tick_size < 1:
        decimals = max(0, int(math.ceil(-math.log10(tick_size))))
        return round(rounded, min(decimals + 1, 8))
    return round(rounded, 2)


def fmt_price(price: float) -> str:
    if price >= 1000:
        return f"{price:.2f}"
    if price >= 10:
        return f"{price:.3f}"
    if price >= 0.1:
        return f"{price:.4f}"
    return f"{price:.6f}"


def split_contracts(total_cts: int) -> tuple:
    """Split contracts into (qty_t1_partial, qty_t2_runner) for 50% scale-out."""
    if total_cts < 2 or SCALE_OUT_PCT <= 0:
        return 0, total_cts
    c1 = max(1, min(total_cts - 1, int(round(total_cts * SCALE_OUT_PCT))))
    return c1, total_cts - c1


def estimate_iso_liq_px(entry_px: float, side: str, tick: float) -> float:
    """Approximate isolated-margin liquidation price for display awareness."""
    if entry_px <= 0 or LEVERAGE <= 1:
        return 0.0
    move_frac = max(0.01, (1.0 / LEVERAGE) - (EST_MAINT_MARGIN_PCT / 100.0))
    raw = entry_px * (1.0 - move_frac) if side == "LONG" else entry_px * (1.0 + move_frac)
    return round_to_tick(max(0.0, raw), tick)


def get_current_balance(trades: list) -> float:
    """Compute live paper wallet balance = STARTING_BALANCE_USD + realised Net_USD."""
    realised = sum(
        to_float(t.get("Net_USD"))
        for t in trades
        if t.get("Status") not in ("OPEN", "PARTIAL_OPEN", "", None)
    )
    return round(max(0.0, STARTING_BALANCE_USD + realised), 2)


def is_excluded_symbol(sym: str, prod_meta: dict = None) -> str:
    """Return exclusion reason string if symbol should not be traded, else empty string."""
    sym_u = sym.strip().upper()
    if SKIP_NON_CRYPTO_RWAS:
        if sym_u in RWA_SYMBOLS:
            return "RWA_PROXY"
        if prod_meta:
            desc = str(prod_meta.get("description") or "").lower()
            tags = " ".join(str(x).lower() for x in (prod_meta.get("tags") or []))
            blob = f"{desc} {tags}"
            if any(k in blob for k in RWA_DESC_KEYWORDS):
                return "RWA_PROXY"
    if sym_u in SKIP_EXTRA_SYMBOLS:
        return "EXCLUDED_SYMBOL"
    if SKIP_MAJORS and sym_u in MAJOR_SYMBOLS:
        return "MAJOR_SKIPPED"
    return ""


# ================= MULTI-CHANNEL ALERTS =================

def normalize_phones(raw: str) -> list:
    phones = []
    for part in raw.split(","):
        p = part.strip().replace(" ", "").replace("-", "")
        if not p:
            continue
        if p.startswith("+"):
            phones.append(p)
        elif len(p) == 10 and p.isdigit():
            phones.append("+91" + p)
        elif len(p) == 12 and p.startswith("91") and p.isdigit():
            phones.append("+" + p)
        else:
            phones.append(p)
    return phones


def send_telegram(message: str, verbose: bool = False) -> str:
    if not TELEGRAM_BOT_TOKEN or not TELEGRAM_CHAT_ID:
        if verbose:
            print("[Warn] TELEGRAM_BOT_TOKEN or TELEGRAM_CHAT_ID is empty.")
        return "Not Configured"
    try:
        url = f"https://api.telegram.org/bot{TELEGRAM_BOT_TOKEN}/sendMessage"
        data = urllib.parse.urlencode({
            "chat_id": TELEGRAM_CHAT_ID,
            "text": message,
        }).encode("utf-8")
        req = urllib.request.Request(url, data=data, method="POST")
        with urllib.request.urlopen(req, timeout=12) as resp:
            resp.read()
        return "OK"
    except Exception as exc:
        print(f"[Warn] Telegram alert failed: {exc}")
        return "FAILED"


def send_email(subject: str, body: str, verbose: bool = False) -> str:
    recipients = [e.strip() for e in ALERT_EMAIL.split(",") if e.strip()]
    if not recipients:
        return "Not Configured"

    if BREVO_API_KEY:
        sender_email = BREVO_SENDER_EMAIL or recipients[0]
        payload = {
            "sender": {"name": "Crypto Perp Scanner High-Prob v3.4", "email": sender_email},
            "to": [{"email": e} for e in recipients],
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
                    "User-Agent": "DeltaPerpScanner/3.4",
                },
                method="POST",
            )
            with urllib.request.urlopen(req, timeout=15) as resp:
                resp.read()
            print("[Info] Email sent via Brevo to ***")
            return "OK"
        except urllib.error.HTTPError as exc:
            err_body = exc.read().decode("utf-8", errors="ignore")[:300]
            print(f"[Warn] Brevo email failed (HTTP {exc.code}): {err_body}")
            if not (GMAIL_USER and GMAIL_APP_PASSWORD):
                return "FAILED"
        except Exception as exc:
            print(f"[Warn] Brevo email failed: {exc}")
            if not (GMAIL_USER and GMAIL_APP_PASSWORD):
                return "FAILED"

    if GMAIL_USER and GMAIL_APP_PASSWORD:
        try:
            msg = EmailMessage()
            msg["Subject"] = subject
            msg["From"] = f"Crypto Perp Scanner High-Prob v3.4 <{GMAIL_USER}>"
            msg["To"] = ", ".join(recipients)
            msg.set_content(body)
            with smtplib.SMTP_SSL("smtp.gmail.com", 465, timeout=15) as smtp:
                smtp.login(GMAIL_USER, GMAIL_APP_PASSWORD)
                smtp.send_message(msg)
            print("[Info] Email sent via Gmail SMTP to ***")
            return "OK"
        except Exception as exc:
            print(f"[Warn] Gmail SMTP failed: {exc}")
            return "FAILED"

    if verbose:
        print("[Warn] ALERT_EMAIL set, but BREVO_API_KEY / GMAIL credentials are empty.")
    return "Not Configured"


def send_sms(message: str, verbose: bool = False, bypass_quiet: bool = False) -> str:
    if not (SMSGATE_USER and SMSGATE_PASS and ALERT_PHONE):
        return "Not Configured"

    if not bypass_quiet and is_sms_quiet_hour(now_ist()):
        print("[Info] SMS skipped (quiet hours active)")
        return "Skipped"

    phones = normalize_phones(ALERT_PHONE)
    if not phones:
        return "Not Configured"

    sms_body = message.strip()
    if len(sms_body) > 300:
        sms_body = sms_body[:297] + "..."

    payload = {
        "textMessage": {"text": sms_body},
        "phoneNumbers": phones,
    }
    sim_num = to_int(SMSGATE_SIM, 0)
    if sim_num > 0:
        payload["simNumber"] = sim_num

    creds = base64.b64encode(f"{SMSGATE_USER}:{SMSGATE_PASS}".encode("utf-8")).decode("ascii")
    try:
        req = urllib.request.Request(
            "https://api.sms-gate.app/3rdparty/v1/message",
            data=json.dumps(payload).encode("utf-8"),
            headers={
                "Authorization": f"Basic {creds}",
                "Content-Type": "application/json",
                "Accept": "application/json",
                "User-Agent": "DeltaPerpScanner/3.4",
            },
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=15) as resp:
            resp.read()
        prefix = phones[0][:3] if phones[0].startswith("+") else ""
        print(f"[Info] SMS queued via SMSGate to {prefix}***")
        return "OK"
    except urllib.error.HTTPError as exc:
        err_body = exc.read().decode("utf-8", errors="ignore")[:300]
        print(f"[Warn] SMSGate failed (HTTP {exc.code}): {err_body}")
        return "FAILED"
    except Exception as exc:
        print(f"[Warn] SMSGate failed: {exc}")
        return "FAILED"


def send_all_alerts(
    subject: str,
    message: str,
    sms_text: str = None,
    enable_sms: bool = True,
    verbose: bool = False,
    bypass_quiet: bool = False,
) -> dict:
    tg_st = send_telegram(message, verbose=verbose)
    em_st = send_email(subject, message, verbose=verbose)
    sms_st = (
        send_sms(sms_text or message, verbose=verbose, bypass_quiet=bypass_quiet)
        if enable_sms
        else "Skipped"
    )
    return {"telegram": tg_st, "email": em_st, "sms": sms_st}


# ================= DELTA EXCHANGE PUBLIC API =================

def api_get(path: str, params: dict = None, timeout: int = 12):
    url = BASE_URL.rstrip("/") + path
    if params:
        url += "?" + urllib.parse.urlencode(params)
    req = urllib.request.Request(
        url,
        headers={
            "Accept": "application/json",
            "User-Agent": "DeltaPerpScanner/3.4",
        },
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        payload = json.loads(resp.read().decode("utf-8"))
    if isinstance(payload, dict) and payload.get("success") is False:
        raise RuntimeError(f"Delta API error on {path}: {payload.get('error')}")
    return payload.get("result", []) if isinstance(payload, dict) else payload


def fetch_perp_products() -> dict:
    """Return symbol -> metadata dict for live USD perpetual futures."""
    rows = api_get("/v2/products", {"contract_types": "perpetual_futures", "states": "live"})
    products = {}
    for p in rows:
        sym = str(p.get("symbol", "")).strip().upper()
        if not sym:
            continue
        quoting = str((p.get("quoting_asset") or {}).get("symbol") or "").upper()
        if quoting and quoting not in ("USD", "USDT", "USDC"):
            continue
        tags = p.get("tags") or []
        if not isinstance(tags, list):
            tags = [str(tags)]
        products[sym] = {
            "tick_size": to_float(p.get("tick_size"), 0.0001),
            "contract_value": to_float(p.get("contract_value"), 1.0),
            "quoting_asset": quoting or "USD",
            "description": str(p.get("description") or ""),
            "tags": tags,
        }
    return products


def fetch_perp_tickers() -> list:
    return api_get("/v2/tickers", {"contract_types": "perpetual_futures"})


def fetch_candles(symbol: str, resolution: str = CANDLE_RESOLUTION, lookback_hours: int = 30) -> list:
    end_ts = int(time.time())
    start_ts = end_ts - int(lookback_hours * 3600)
    rows = api_get(
        "/v2/history/candles",
        {
            "resolution": resolution,
            "symbol": symbol,
            "start": start_ts,
            "end": end_ts,
        },
    )
    if not isinstance(rows, list):
        return []
    cleaned = []
    for c in rows:
        t = to_int(c.get("time"))
        o = to_float(c.get("open"))
        h = to_float(c.get("high"))
        l = to_float(c.get("low"))
        cl = to_float(c.get("close"))
        v = to_float(c.get("volume"))
        if t > 0 and cl > 0:
            cleaned.append({"time": t, "open": o, "high": h, "low": l, "close": cl, "volume": v})
    cleaned.sort(key=lambda x: x["time"])
    return cleaned


# ================= TECHNICAL & STRUCTURE HELPERS =================

def compute_ema(values: list, period: int) -> list:
    if not values:
        return []
    k = 2.0 / (period + 1.0)
    ema = [values[0]]
    for v in values[1:]:
        ema.append(v * k + ema[-1] * (1.0 - k))
    return ema


def find_pivots(candles: list, left: int = 2, right: int = 2) -> tuple:
    highs, lows = [], []
    n = len(candles)
    for i in range(left, n - right):
        hi = candles[i]["high"]
        lo = candles[i]["low"]
        if all(hi >= candles[j]["high"] for j in range(i - left, i + right + 1) if j != i):
            highs.append((i, hi))
        if all(lo <= candles[j]["low"] for j in range(i - left, i + right + 1) if j != i):
            lows.append((i, lo))
    return highs, lows


def compute_volume_profile(candles: list, num_bins: int = 24) -> dict:
    if not candles:
        return {"poc": 0.0, "vah": 0.0, "val": 0.0}
    lo = min(c["low"] for c in candles)
    hi = max(c["high"] for c in candles)
    if hi <= lo:
        return {"poc": hi, "vah": hi, "val": lo}

    step = (hi - lo) / num_bins
    if step <= 0:
        mid = (hi + lo) / 2.0
        return {"poc": mid, "vah": hi, "val": lo}

    bins = [0.0] * num_bins
    for c in candles:
        vol = max(c["volume"], 0.0)
        if vol <= 0:
            continue
        b_start = max(0, min(num_bins - 1, int((c["low"] - lo) / step)))
        b_end = max(0, min(num_bins - 1, int((c["high"] - lo) / step)))
        if b_start > b_end:
            b_start, b_end = b_end, b_start
        share = vol / (b_end - b_start + 1)
        for b in range(b_start, b_end + 1):
            bins[b] += share

    total_vol = sum(bins)
    if total_vol <= 0:
        mid = (hi + lo) / 2.0
        return {"poc": mid, "vah": hi, "val": lo}

    poc_idx = max(range(num_bins), key=lambda i: bins[i])
    poc_px = lo + (poc_idx + 0.5) * step

    va_vol = bins[poc_idx]
    left_i = poc_idx
    right_i = poc_idx
    target = total_vol * 0.70
    while va_vol < target and (left_i > 0 or right_i < num_bins - 1):
        lv = bins[left_i - 1] if left_i > 0 else -1.0
        rv = bins[right_i + 1] if right_i < num_bins - 1 else -1.0
        if rv >= lv and right_i < num_bins - 1:
            right_i += 1
            va_vol += bins[right_i]
        elif left_i > 0:
            left_i -= 1
            va_vol += bins[left_i]
        else:
            break

    return {"poc": poc_px, "vah": lo + (right_i + 1) * step, "val": lo + left_i * step}


def analyze_htf_trend(candles: list, current_price: float, ema_fast_n: int = 20, ema_slow_n: int = 50) -> dict:
    if len(candles) < 12:
        return {"trend": "RANGE", "ema_fast": current_price, "ema_slow": current_price, "swing_highs": [], "swing_lows": []}

    closes = [c["close"] for c in candles]
    e_fast = compute_ema(closes, min(ema_fast_n, len(closes)))
    e_slow = compute_ema(closes, min(ema_slow_n, len(closes)))
    ef_now = e_fast[-1]
    es_now = e_slow[-1]
    ef_prev = e_fast[-4] if len(e_fast) >= 4 else e_fast[0]

    p_highs, p_lows = find_pivots(candles, left=2, right=2)
    hh_hl = (
        len(p_highs) >= 2 and len(p_lows) >= 2
        and p_highs[-1][1] > p_highs[-2][1]
        and p_lows[-1][1] > p_lows[-2][1]
    )
    lh_ll = (
        len(p_highs) >= 2 and len(p_lows) >= 2
        and p_highs[-1][1] < p_highs[-2][1]
        and p_lows[-1][1] < p_lows[-2][1]
    )

    bull_score = (1 if current_price > ef_now else 0) + (1 if ef_now > es_now else 0) + (1 if ef_now > ef_prev else 0) + (1 if hh_hl else 0)
    bear_score = (1 if current_price <= ef_now else 0) + (1 if ef_now < es_now else 0) + (1 if ef_now < ef_prev else 0) + (1 if lh_ll else 0)

    if bull_score >= 3 and current_price >= es_now * 0.997:
        trend = "UP"
    elif bear_score >= 3 and current_price <= es_now * 1.003:
        trend = "DOWN"
    else:
        trend = "RANGE"

    return {
        "trend": trend,
        "ema_fast": ef_now,
        "ema_slow": es_now,
        "swing_highs": [px for _, px in p_highs[-6:]],
        "swing_lows": [px for _, px in p_lows[-6:]],
    }


def extract_pdh_pdl(candles_1h: list, candles_4h: list, utc_day_start_ts: int) -> tuple:
    prev_start = utc_day_start_ts - 86400
    prev_bars = [c for c in candles_1h if prev_start <= c["time"] < utc_day_start_ts]
    if len(prev_bars) < 6:
        prev_bars = [c for c in candles_4h if prev_start <= c["time"] < utc_day_start_ts]
    if not prev_bars:
        return 0.0, 0.0
    return max(c["high"] for c in prev_bars), min(c["low"] for c in prev_bars)


def compute_candle_metrics(candles: list, current_price: float, utc_day_start_ts: int) -> dict:
    if len(candles) < max(ATR_PERIOD, CHOP_PERIOD) + 5:
        return None

    trs = []
    for i in range(1, len(candles)):
        cur = candles[i]
        prev_close = candles[i - 1]["close"]
        trs.append(max(cur["high"] - cur["low"], abs(cur["high"] - prev_close), abs(cur["low"] - prev_close)))

    atr = sum(trs[-ATR_PERIOD:]) / ATR_PERIOD
    atr_pct = (atr / current_price * 100.0) if current_price > 0 else 0.0

    chop_bars = candles[-CHOP_PERIOD:]
    sum_tr = sum(trs[-CHOP_PERIOD:])
    denom = max(c["high"] for c in chop_bars) - min(c["low"] for c in chop_bars)
    if denom > 0 and sum_tr > 0:
        chop = round(max(0.0, min(100.0, 100.0 * math.log10(sum_tr / denom) / math.log10(CHOP_PERIOD))), 1)
    else:
        chop = 50.0

    squeeze_break = False
    if len(candles) >= 35:
        closes = [c["close"] for c in candles]
        bb_widths = []
        for idx in range(len(closes) - 15, len(closes)):
            win = closes[idx - 19 : idx + 1]
            mean = sum(win) / 20.0
            sd = math.sqrt(sum((x - mean) ** 2 for x in win) / 20.0)
            bb_widths.append((4.0 * sd / mean) if mean > 0 else 0.0)
        if len(bb_widths) >= 10:
            prior_min_bw = min(bb_widths[:-2])
            avg_bw = sum(bb_widths[:-2]) / len(bb_widths[:-2])
            squeeze_break = (prior_min_bw < avg_bw * 0.85) and (bb_widths[-1] > prior_min_bw * 1.12)

    today_candles = [c for c in candles if c["time"] >= utc_day_start_ts] or candles[-16:]
    utc_open = today_candles[0]["open"]
    day_high = max(max(c["high"] for c in today_candles), current_price)
    day_low = min(min(c["low"] for c in today_candles), current_price)
    rng = day_high - day_low
    range_pos = ((current_price - day_low) / rng) if rng > 0 else 0.5
    open_chg_pct = ((current_price - utc_open) / utc_open * 100.0) if utc_open > 0 else 0.0

    pv_sum = sum(((c["high"] + c["low"] + c["close"]) / 3.0) * c["volume"] for c in today_candles)
    v_sum = sum(c["volume"] for c in today_candles)
    vwap = (pv_sum / v_sum) if v_sum > 0 else current_price
    vwap_atr_dist = ((current_price - vwap) / atr) if atr > 0 else 0.0

    vp = compute_volume_profile(today_candles)

    vols = [c["volume"] for c in candles]
    if len(vols) >= 22:
        base_avg = sum(vols[-22:-2]) / 20.0
        vol_ratio = (max(vols[-2], vols[-1]) / base_avg) if base_avg > 0 else 1.0
    else:
        vol_ratio = 1.0

    closed_bar = candles[-2]
    live_bar = candles[-1]
    prior_window = candles[-14:-2] if len(candles) >= 14 else candles[:-2]
    prior_hi = max(c["high"] for c in prior_window) if prior_window else closed_bar["high"]
    prior_lo = min(c["low"] for c in prior_window) if prior_window else closed_bar["low"]

    bos_up = (closed_bar["close"] > prior_hi) or (current_price > prior_hi and closed_bar["close"] > closed_bar["open"])
    bos_down = (closed_bar["close"] < prior_lo) or (current_price < prior_lo and closed_bar["close"] < closed_bar["open"])

    def upper_wick_ratio(bar: dict) -> float:
        r = bar["high"] - bar["low"]
        return ((bar["high"] - max(bar["open"], bar["close"])) / r) if (r >= atr * 0.45 and r > 0) else 0.0

    def lower_wick_ratio(bar: dict) -> float:
        r = bar["high"] - bar["low"]
        return ((min(bar["open"], bar["close"]) - bar["low"]) / r) if (r >= atr * 0.45 and r > 0) else 0.0

    rej_wick_up = round(max(upper_wick_ratio(closed_bar), upper_wick_ratio(live_bar)), 2)
    rej_wick_down = round(max(lower_wick_ratio(closed_bar), lower_wick_ratio(live_bar)), 2)

    recent_24 = candles[-24:]
    p_hi_15, p_lo_15 = find_pivots(recent_24, left=2, right=1)
    swing_low_15m = p_lo_15[-1][1] if p_lo_15 else min(c["low"] for c in candles[-8:])
    swing_high_15m = p_hi_15[-1][1] if p_hi_15 else max(c["high"] for c in candles[-8:])

    bar1_chg = ((live_bar["close"] - live_bar["open"]) / live_bar["open"] * 100.0) if live_bar["open"] > 0 else 0.0
    closed1_chg = ((closed_bar["close"] - closed_bar["open"]) / closed_bar["open"] * 100.0) if closed_bar["open"] > 0 else 0.0
    two_bar_base = candles[-3]["close"] if len(candles) >= 3 else closed_bar["open"]
    bar2_chg = ((current_price - two_bar_base) / two_bar_base * 100.0) if two_bar_base > 0 else 0.0

    return {
        "atr": atr,
        "atr_pct": round(atr_pct, 2),
        "chop": chop,
        "squeeze_break": squeeze_break,
        "utc_open": utc_open,
        "day_high": day_high,
        "day_low": day_low,
        "range_pos": round(range_pos, 2),
        "open_chg_pct": round(open_chg_pct, 2),
        "vwap": vwap,
        "vwap_atr_dist": round(vwap_atr_dist, 2),
        "poc": vp["poc"],
        "vah": vp["vah"],
        "val": vp["val"],
        "vol_ratio": round(vol_ratio, 2),
        "bos_up": bos_up,
        "bos_down": bos_down,
        "rej_wick_up": rej_wick_up,
        "rej_wick_down": rej_wick_down,
        "swing_low_15m": swing_low_15m,
        "swing_high_15m": swing_high_15m,
        "bar1_chg": round(bar1_chg, 2),
        "closed1_chg": round(closed1_chg, 2),
        "bar2_chg": round(bar2_chg, 2),
    }


def extract_ticker_metrics(t: dict) -> dict:
    quotes = t.get("quotes") or {}
    bid = to_float(quotes.get("best_bid"))
    ask = to_float(quotes.get("best_ask"))
    close_px = to_float(t.get("close"))
    mark_px = to_float(t.get("mark_price"))
    spot_px = to_float(t.get("spot_price"))
    open_24h = to_float(t.get("open"))
    price = close_px or mark_px or ((bid + ask) / 2.0 if (bid > 0 and ask > 0) else 0.0)

    mid = (bid + ask) / 2.0 if (bid > 0 and ask > 0) else price
    spread_pct = round(((ask - bid) / mid) * 100.0, 4) if (bid > 0 and ask >= bid and mid > 0) else -1.0

    chg_24h = to_float(t.get("mark_change_24h"), None)
    if chg_24h is None:
        chg_24h = ((price - open_24h) / open_24h * 100.0) if (open_24h > 0 and price > 0) else 0.0

    turnover_usd = to_float(t.get("turnover_usd") or t.get("turnover"))
    oi_usd = to_float(t.get("oi_value_usd"))
    if oi_usd <= 0:
        oi_usd = to_float(t.get("oi")) * price
    oi_chg_6h = to_float(t.get("oi_change_usd_6h"), 0.0)

    funding_pct = to_float(t.get("funding_rate"), 0.0)
    basis_pct = round(((mark_px - spot_px) / spot_px) * 100.0, 3) if (mark_px > 0 and spot_px > 0) else 0.0

    return {
        "Symbol": str(t.get("symbol", "")).strip().upper(),
        "Price": price,
        "Mark": mark_px or price,
        "Spot": spot_px or price,
        "Basis%": basis_pct,
        "Bid": bid,
        "Ask": ask,
        "Spread%": spread_pct,
        "Chg24h%": round(chg_24h, 2),
        "Turnover_USD": turnover_usd,
        "OI_USD": oi_usd,
        "OI_Chg6h_USD": oi_chg_6h,
        "Funding%": round(funding_pct, 4),
    }


def classify_btc_regime(btc_open_chg_pct: float, btc_cm: dict) -> dict:
    if btc_open_chg_pct >= BTC_BIAS_PCT:
        allowed, regime = "LONG", "BULLISH (LONG ONLY)"
    elif btc_open_chg_pct <= -BTC_BIAS_PCT:
        allowed, regime = "SHORT", "BEARISH (SHORT ONLY)"
    else:
        allowed, regime = "BOTH", "FLAT (BOTH)"

    shock = "NONE"
    if btc_cm:
        b1 = min(btc_cm["bar1_chg"], btc_cm["closed1_chg"])
        p1 = max(btc_cm["bar1_chg"], btc_cm["closed1_chg"])
        b2 = btc_cm["bar2_chg"]
        if b1 <= -BTC_SHOCK_1BAR_PCT or b2 <= -BTC_SHOCK_2BAR_PCT:
            shock = "DUMP"
        elif p1 >= BTC_SHOCK_1BAR_PCT or b2 >= BTC_SHOCK_2BAR_PCT:
            shock = "PUMP"

    return {"allowed": allowed, "regime": regime, "shock": shock}


def load_prev_state():
    if not os.path.exists(STATE_FILE):
        return {}, -1.0
    try:
        with open(STATE_FILE, "r", encoding="utf-8") as f:
            state = json.load(f)
        elapsed_mins = (time.time() - float(state.get("ts", 0))) / 60.0
        if MIN_CONFIRM_MINS <= elapsed_mins <= MAX_CONFIRM_MINS:
            return state.get("coins", {}), elapsed_mins
        return {}, elapsed_mins
    except Exception:
        return {}, -1.0


def save_current_state(results: list):
    os.makedirs(CACHE_DIR, exist_ok=True)
    payload = {
        "ts": time.time(),
        "coins": {
            r["Symbol"]: {
                "Side": r["Side"],
                "Price": r["Price"],
                "Score": r["Score"],
                "OI_USD": r["OI_USD"],
            }
            for r in results
        },
    }
    with open(STATE_FILE, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2)


def nearest_htf_level(side: str, price: float, htf4: dict, htf1: dict, pdh: float, pdl: float) -> tuple:
    candidates = []
    if side == "LONG":
        if pdh > price * 1.001:
            candidates.append((pdh, "PDH"))
        for lvl in htf4.get("swing_highs", []):
            if lvl > price * 1.001:
                candidates.append((lvl, "4H-Hi"))
        for lvl in htf1.get("swing_highs", []):
            if lvl > price * 1.001:
                candidates.append((lvl, "1H-Hi"))
        if not candidates:
            return 0.0, "CLEAR", 9.9
        lvl_px, lbl = min(candidates, key=lambda x: x[0])
        return lvl_px, lbl, round((lvl_px - price) / price * 100.0, 2)
    else:
        if 0 < pdl < price * 0.999:
            candidates.append((pdl, "PDL"))
        for lvl in htf4.get("swing_lows", []):
            if 0 < lvl < price * 0.999:
                candidates.append((lvl, "4H-Lo"))
        for lvl in htf1.get("swing_lows", []):
            if 0 < lvl < price * 0.999:
                candidates.append((lvl, "1H-Lo"))
        if not candidates:
            return 0.0, "CLEAR", 9.9
        lvl_px, lbl = max(candidates, key=lambda x: x[0])
        return lvl_px, lbl, round((price - lvl_px) / price * 100.0, 2)


def classify_oi_quadrant(side: str, oi_chg_pct: float, oi_chg_6h: float, has_prev_oi: bool) -> str:
    oi_up = (oi_chg_pct > 0.05) if has_prev_oi else (oi_chg_6h > 0)
    if side == "LONG":
        return "LONG BUILD" if oi_up else "SHORT COVER"
    return "SHORT BUILD" if oi_up else "LONG UNWIND"


def score_and_build_order(
    tk: dict,
    cm: dict,
    htf4: dict,
    htf1: dict,
    pdh: float,
    pdl: float,
    prod: dict,
    btc_info: dict,
    prev_coins: dict,
    in_session: bool,
):
    sym = tk["Symbol"]
    price = tk["Price"]
    open_chg = cm["open_chg_pct"]
    if abs(open_chg) < MIN_ABS_MOVE_PCT:
        return None

    side = "LONG" if open_chg > 0 else "SHORT"
    want_trend = "UP" if side == "LONG" else "DOWN"
    opp_trend = "DOWN" if side == "LONG" else "UP"

    btc_ok = btc_info is not None
    btc_open_chg = btc_info["open_chg_pct"] if btc_ok else 0.0
    allowed_side = btc_info["allowed"] if btc_ok else "BOTH"
    btc_shock = btc_info.get("shock", "NONE") if btc_ok else "NONE"

    if not btc_ok:
        btc_align = "UNKNOWN"
    elif sym == "BTCUSD":
        btc_align = "WITH" if allowed_side != "BOTH" else "FLAT"
    elif allowed_side == "BOTH":
        btc_align = "FLAT"
    elif allowed_side == side:
        btc_align = "WITH"
    else:
        btc_align = "AGAINST"

    btc_bias_ok = (not ENFORCE_BTC_BIAS) or (btc_align != "AGAINST")
    btc_shock_blocked = (
        ENFORCE_BTC_SHOCK
        and sym != "BTCUSD"
        and ((side == "LONG" and btc_shock == "DUMP") or (side == "SHORT" and btc_shock == "PUMP"))
    )

    t4, t1 = htf4["trend"], htf1["trend"]
    if t4 == want_trend and t1 == want_trend:
        htf_align, htf_ok = "4H+1H", True
    elif t1 == want_trend and t4 == "RANGE":
        htf_align, htf_ok = "1H-ONLY", True
    elif t4 == want_trend and t1 == "RANGE":
        htf_align, htf_ok = "4H-ONLY", True
    elif t1 == want_trend and t4 == opp_trend:
        htf_align, htf_ok = "1H-REV", False
    else:
        htf_align, htf_ok = "COUNTER", False
    if not ENFORCE_HTF_ALIGN:
        htf_ok = True

    wall_px, wall_lbl, htf_runway_pct = nearest_htf_level(side, price, htf4, htf1, pdh, pdl)

    tick = prod.get("tick_size", 0.0001)
    spread_pct = tk["Spread%"]

    # Immediate Taker Market entry (cross top-of-book spread)
    taker_raw = tk["Ask"] if side == "LONG" else tk["Bid"]
    entry_px = round_to_tick(taker_raw, tick) if (spread_pct >= 0 and taker_raw > 0) else 0.0

    atr = cm["atr"]
    sl_mode = "ATR"
    too_tight_sl = False
    too_wide_sl = False
    nat_sl_pct = 0.0
    if entry_px > 0:
        min_sl_dist = entry_px * (MIN_SL_PCT / 100.0)
        max_sl_dist = entry_px * (MAX_SL_PCT / 100.0)
        atr_sl_dist = max(atr * SL_ATR_MULT, 0.0)

        if side == "LONG":
            raw_swing = cm["swing_low_15m"] - atr * SWING_SL_ATR_BUFFER
            swing_dist = entry_px - raw_swing
        else:
            raw_swing = cm["swing_high_15m"] + atr * SWING_SL_ATR_BUFFER
            swing_dist = raw_swing - entry_px

        # Prefer clean 15m swing SL if inside [0, MAX_SL_PCT]; else evaluate un-clamped ATR SL
        if 0 < swing_dist <= max_sl_dist:
            nat_sl_dist = swing_dist
            sl_mode = "SWING"
        else:
            nat_sl_dist = atr_sl_dist
            sl_mode = "ATR"

        nat_sl_pct = round((nat_sl_dist / entry_px) * 100.0, 2)

        if nat_sl_dist < min_sl_dist:
            if SKIP_SUB_MIN_SL:
                too_tight_sl = True
                sl_dist = nat_sl_dist
            else:
                sl_dist = min_sl_dist
                sl_mode = "FLOOR"
        elif nat_sl_dist > max_sl_dist:
            if SKIP_WIDE_SL:
                too_wide_sl = True
                sl_dist = nat_sl_dist
            else:
                sl_dist = max_sl_dist
                sl_mode = "CAP"
        else:
            sl_dist = nat_sl_dist

        if side == "LONG":
            sl_px = round_to_tick(entry_px - sl_dist, tick)
            t1_px = round_to_tick(entry_px + sl_dist * T1_PARTIAL_RR, tick)
            t2_px = round_to_tick(entry_px + sl_dist * T2_RUNNER_RR, tick)
            be_lock_px = round_to_tick(entry_px + sl_dist * BREAKEVEN_LOCK_R, tick)
        else:
            sl_px = round_to_tick(entry_px + sl_dist, tick)
            t1_px = round_to_tick(entry_px - sl_dist * T1_PARTIAL_RR, tick)
            t2_px = round_to_tick(entry_px - sl_dist * T2_RUNNER_RR, tick)
            be_lock_px = round_to_tick(entry_px - sl_dist * BREAKEVEN_LOCK_R, tick)
        sl_pct = round(abs(entry_px - sl_px) / entry_px * 100.0, 2)
        est_liq_px = estimate_iso_liq_px(entry_px, side, tick)
    else:
        sl_px = t1_px = t2_px = be_lock_px = est_liq_px = sl_pct = 0.0

    taker_rt_pct = eff_taker_fee_pct() * 2.0
    taker_fee_r = round(taker_rt_pct / sl_pct, 3) if sl_pct > 0 else 0.0
    est_acct_sl_pct = round(sl_pct * MARGIN_ALLOC_PCT * LEVERAGE, 2)

    req_runway = max(MIN_HTF_RUNWAY_PCT, sl_pct * MIN_HTF_RUNWAY_R)
    htf_runway_ok = (not ENFORCE_HTF_RUNWAY) or (wall_lbl == "CLEAR") or (htf_runway_pct >= req_runway)

    # ================= 100-POINT STRICT STRUCTURE SCORE =================
    score = 0

    if htf_align == "4H+1H":
        score += 15
    elif htf_align in ("1H-ONLY", "4H-ONLY"):
        score += 10
    elif htf_align == "1H-REV":
        score += 5

    if wall_lbl == "CLEAR" or htf_runway_pct >= max(2.0, sl_pct * 1.5):
        score += 7
    elif htf_runway_ok:
        score += 4

    if sym == "BTCUSD":
        rs = abs(open_chg)
        if rs >= 2.0:
            score += 15
        elif rs >= 1.2:
            score += 11
        elif rs >= 0.8:
            score += 7
    else:
        rs = (open_chg - btc_open_chg) if side == "LONG" else (btc_open_chg - open_chg)
        if btc_align == "WITH":
            if rs >= 2.0:
                score += 15
            elif rs >= 1.0:
                score += 11
            elif rs >= 0.3:
                score += 7
            elif rs >= 0.0:
                score += 4
        elif btc_align == "AGAINST":
            if rs >= 3.5:
                score += 7
            elif rs >= 2.5:
                score += 4
        else:
            if rs >= 2.5:
                score += 15
            elif rs >= 1.5:
                score += 11
            elif rs >= 0.8:
                score += 7

    rng_pos = cm["range_pos"]
    vwap_dist = cm["vwap_atr_dist"]
    vwap_aligned = (vwap_dist > 0) if side == "LONG" else (vwap_dist < 0)
    vwap_not_stretched = abs(vwap_dist) <= MAX_VWAP_ATR_DIST
    poc_aligned = (price >= cm["poc"]) if side == "LONG" else (price <= cm["poc"])
    bos_ok = cm["bos_up"] if side == "LONG" else cm["bos_down"]
    chop = cm["chop"]
    chop_ok = (not ENFORCE_CHOP_GATE) or (chop <= MAX_CHOP_INDEX)

    if (side == "LONG" and rng_pos >= 0.80) or (side == "SHORT" and rng_pos <= 0.20):
        score += 5
    elif (side == "LONG" and rng_pos >= 0.68) or (side == "SHORT" and rng_pos <= 0.32):
        score += 2

    if vwap_aligned and vwap_not_stretched:
        score += 5
    elif vwap_aligned:
        score += 2
    if poc_aligned:
        score += 3
    if bos_ok:
        score += 4
    if chop <= 50.0:
        score += 4
    elif chop <= MAX_CHOP_INDEX:
        score += 2
    if cm["squeeze_break"]:
        score += 2
    if abs(open_chg) > 10.0:
        score -= 5

    oi_usd = tk["OI_USD"]
    if oi_usd >= 10_000_000:
        score += 8
    elif oi_usd >= 2_000_000:
        score += 5
    elif oi_usd >= 500_000:
        score += 3

    prev = prev_coins.get(sym)
    has_prev_oi = bool(prev and to_float(prev.get("OI_USD")) > 0)
    oi_chg_pct = ((oi_usd - to_float(prev["OI_USD"])) / to_float(prev["OI_USD"]) * 100.0) if has_prev_oi else 0.0
    oi_quad = classify_oi_quadrant(side, oi_chg_pct, tk["OI_Chg6h_USD"], has_prev_oi)

    if oi_quad in ("LONG BUILD", "SHORT BUILD"):
        score += 10 if (has_prev_oi and oi_chg_pct >= 0.5) else 7
    else:
        score += 2

    fund = tk["Funding%"]
    basis = tk["Basis%"]
    crowded_funding = (side == "LONG" and fund > MAX_CROWDED_FUNDING) or (
        side == "SHORT" and fund < -MAX_CROWDED_FUNDING
    )
    basis_stretched = (side == "LONG" and basis > MAX_EXTREME_BASIS_PCT) or (
        side == "SHORT" and basis < -MAX_EXTREME_BASIS_PCT
    )

    if side == "LONG":
        if -0.02 <= fund <= 0.015:
            score += 9
        elif fund < -0.02:
            score += 8
        elif fund <= 0.035:
            score += 5
        elif fund <= MAX_CROWDED_FUNDING:
            score += 2
    else:
        if -0.015 <= fund <= 0.02:
            score += 9
        elif fund > 0.02:
            score += 8
        elif fund >= -0.035:
            score += 5
        elif fund >= -MAX_CROWDED_FUNDING:
            score += 2
    if not basis_stretched:
        score += 3

    t_usd = tk["Turnover_USD"]
    vol_ratio = cm["vol_ratio"]
    if t_usd >= 10_000_000:
        score += 3
    elif t_usd >= 2_000_000:
        score += 2
    if vol_ratio >= 1.5:
        score += 3
    elif vol_ratio >= 1.1:
        score += 2
    if 0 <= spread_pct <= 0.05:
        score += 4
    elif 0 <= spread_pct <= MAX_SPREAD_PCT:
        score += 2

    score = max(0, min(100, score))

    # ================= GATES & 2-SCAN CONFIRMATION =================
    liq_issues = []
    if spread_pct < 0:
        liq_issues.append("NoBidAsk")
    elif spread_pct > MAX_SPREAD_PCT:
        liq_issues.append(f"Spr>{MAX_SPREAD_PCT}%")
    if oi_usd < MIN_OI_USD:
        liq_issues.append(f"OI<${int(MIN_OI_USD/1000)}k")
    if t_usd < MIN_TURNOVER_USD:
        liq_issues.append(f"Vol<${int(MIN_TURNOVER_USD/1000)}k")
    liq_ok = len(liq_issues) == 0

    rej_wick = cm["rej_wick_up"] if side == "LONG" else cm["rej_wick_down"]
    wick_ok = (not ENFORCE_WICK_GUARD) or (rej_wick <= MAX_REJ_WICK_RATIO)
    bos_gate_ok = (not REQUIRE_BOS) or bos_ok

    strong_pos = (side == "LONG" and rng_pos >= 0.76) or (side == "SHORT" and rng_pos <= 0.24)
    not_chasing = abs(open_chg) <= MAX_CHASE_MOVE_PCT
    core_structure = strong_pos and vwap_aligned and vwap_not_stretched and not_chasing and bos_gate_ok
    base_qualified = score >= ENTRY_MIN_SCORE and core_structure

    price_confirmed = False
    oi_confirmed = False

    if btc_shock_blocked and core_structure and score >= MIN_SCORE_TO_SHOW:
        action = "BTC SHOCK"
    elif not btc_bias_ok and core_structure and score >= MIN_SCORE_TO_SHOW:
        action = "AGAINST BTC"
    elif not htf_ok and core_structure and score >= MIN_SCORE_TO_SHOW:
        action = "AGAINST HTF"
    elif not htf_runway_ok and core_structure and score >= MIN_SCORE_TO_SHOW:
        action = "NEAR HTF LEVEL"
    elif not chop_ok and core_structure and score >= MIN_SCORE_TO_SHOW:
        action = "CHOPPY"
    elif not wick_ok and core_structure and score >= MIN_SCORE_TO_SHOW:
        action = "WICK REJECT"
    elif too_tight_sl and core_structure and score >= MIN_SCORE_TO_SHOW:
        action = "TIGHT SL"
    elif too_wide_sl and core_structure and score >= MIN_SCORE_TO_SHOW:
        action = "WIDE SL"
    elif base_qualified:
        if not liq_ok:
            action = "ILLIQUID"
        elif crowded_funding:
            action = "CROWDED FUND"
        elif prev and prev.get("Side") == side and prev.get("Score", 0) >= ENTRY_MIN_SCORE:
            prev_px = to_float(prev.get("Price"))
            px_ext_pct = (
                ((price - prev_px) / prev_px * 100.0)
                if (side == "LONG" and prev_px > 0)
                else (((prev_px - price) / prev_px * 100.0) if prev_px > 0 else 0.0)
            )
            price_confirmed = px_ext_pct >= MIN_CONFIRM_PRICE_PCT
            oi_confirmed = (not has_prev_oi) or (oi_chg_pct >= MIN_CONFIRM_OI_CHG_PCT)

            if price_confirmed and oi_confirmed:
                action = f"{side} NOW" if in_session else "OUT OF SESSION"
            else:
                action = "HOLD/FLAT"
        else:
            action = "WATCH 1/2"
    else:
        action = "SKIP"

    if not btc_ok and action != "SKIP":
        action = "DATA FAIL"

    why = []
    if action == "BTC SHOCK":
        why.append(f"BTC 15m {btc_shock.lower()} shock")
    elif action == "AGAINST BTC":
        why.append(f"against BTC (open {btc_open_chg:+.2f}%)")
    elif action == "AGAINST HTF":
        why.append(f"against HTF (4H:{t4} 1H:{t1})")
    elif action == "NEAR HTF LEVEL":
        why.append(f"near {wall_lbl} {fmt_price(wall_px)} ({htf_runway_pct:.2f}% away)")
    elif action == "CHOPPY":
        why.append(f"choppy 15m (CHOP {chop:.1f}>{MAX_CHOP_INDEX})")
    elif action == "WICK REJECT":
        why.append(f"wick rejection ({int(rej_wick*100)}%)")
    elif action == "TIGHT SL":
        why.append(f"SL too tight ({nat_sl_pct:.2f}%<{MIN_SL_PCT:.2f}%; fee drag {taker_fee_r:.2f}R)")
    elif action == "WIDE SL":
        why.append(f"SL too wide for 50%@{LEVERAGE}x ({nat_sl_pct:.2f}%>{MAX_SL_PCT:.2f}%; ~{est_acct_sl_pct:.1f}% acct risk)")
    elif action == "CROWDED FUND":
        why.append(f"crowded funding {fund:+.4f}%")
    elif action == "ILLIQUID":
        why.append(",".join(liq_issues))
    elif action == "WATCH 1/2":
        why.append("waiting for 2nd scan")
    elif action == "HOLD/FLAT":
        if not price_confirmed:
            why.append("price did not extend enough")
        if not oi_confirmed:
            why.append(f"OI dropped {oi_chg_pct:+.2f}%")
    elif action == "SKIP":
        if not btc_bias_ok:
            why.append(f"against BTC (open {btc_open_chg:+.2f}%)")
        if not htf_ok:
            why.append(f"against HTF (4H:{t4} 1H:{t1})")
        if not htf_runway_ok:
            why.append(f"near {wall_lbl} ({htf_runway_pct:.2f}%)")
        if not chop_ok:
            why.append(f"choppy (CHOP {chop:.1f})")
        if not wick_ok:
            why.append(f"wick rejection ({int(rej_wick*100)}%)")
        if too_tight_sl:
            why.append(f"SL {nat_sl_pct:.2f}%<{MIN_SL_PCT:.2f}%")
        if too_wide_sl:
            why.append(f"SL {nat_sl_pct:.2f}%>{MAX_SL_PCT:.2f}%")
        if not bos_gate_ok:
            why.append("no 15m BOS")
        if score < ENTRY_MIN_SCORE:
            why.append(f"score {score}<{ENTRY_MIN_SCORE}")
        if not strong_pos:
            why.append(f"range {rng_pos:.2f} weak")
        if not vwap_aligned:
            why.append("wrong side of VWAP")
        elif not vwap_not_stretched:
            why.append(f"stretched {abs(vwap_dist):.1f} ATR from VWAP")
        if not not_chasing:
            why.append(f"already moved {abs(open_chg):.1f}%")

    return {
        "Action": action,
        "Score": score,
        "Side": side,
        "Symbol": sym,
        "Price": price,
        "OpenChg%": open_chg,
        "Chg24h%": tk["Chg24h%"],
        "RS": round(rs, 2),
        "BTCOpenChg%": btc_open_chg if btc_ok else "",
        "BTCAlign": btc_align,
        "BTCShock": btc_shock,
        "Trend4H": t4,
        "Trend1H": t1,
        "HTFAlign": htf_align,
        "HTFWall": f"{wall_lbl}:{fmt_price(wall_px)}" if wall_px > 0 else "CLEAR",
        "HTFRun%": htf_runway_pct,
        "CHOP": chop,
        "Squeeze": "YES" if cm["squeeze_break"] else "NO",
        "BOS": "YES" if bos_ok else "NO",
        "RejWick%": int(rej_wick * 100),
        "POC": round_to_tick(cm["poc"], tick),
        "Rng": rng_pos,
        "VWAP_ATR": vwap_dist,
        "ATR%": cm["atr_pct"],
        "VolRatio": vol_ratio,
        "Turnover_M": round(t_usd / 1e6, 2),
        "OI_M": round(oi_usd / 1e6, 2),
        "OI_USD": round(oi_usd, 2),
        "OI_d%": round(oi_chg_pct, 2),
        "OIQuad": oi_quad,
        "Funding%": fund,
        "Basis%": basis,
        "Spread%": spread_pct if spread_pct >= 0 else "N/A",
        "LiqNote": ",".join(liq_issues) if liq_issues else "OK",
        "ContractVal": prod.get("contract_value", 1.0),
        "SLMode": sl_mode,
        "Entry": entry_px,
        "SL": sl_px,
        "SL%": sl_pct,
        "EstLiq": est_liq_px,
        "T1": t1_px,
        "T2": t2_px,
        "BELock": be_lock_px,
        "TakerFeeR": taker_fee_r,
        "Why": "; ".join(why),
    }


TRADE_COLS = [
    "Date", "Time", "OpenTS", "Symbol", "Side", "Score", "ContractVal",
    "Wallet_USD", "Margin_USD", "Leverage", "Notional_USD", "Contracts",
    "Qty1", "Qty2", "Risk_USD", "Risk_Pct",
    "Entry", "SL", "ActiveSL", "EstLiq", "T1", "T2", "BELock",
    "ScaledOut", "PartialTime", "PartialNet_USD", "PartialFee_USD",
    "Status", "ExitTime", "Exit", "Fee_USD", "Net_USD", "R_Mult",
]
SIGNAL_COLS = [
    "Date", "Time", "Action", "Symbol", "Side", "Score", "Price", "OpenChg%",
    "Chg24h%", "RS", "BTCOpenChg%", "BTCAlign", "BTCShock", "Trend4H", "Trend1H",
    "HTFAlign", "HTFWall", "HTFRun%", "CHOP", "Squeeze", "BOS", "RejWick%",
    "POC", "Rng", "VWAP_ATR", "ATR%", "VolRatio", "Turnover_M", "OI_M", "OI_d%",
    "OIQuad", "Funding%", "Basis%", "Spread%", "SLMode",
    "Entry", "SL", "SL%", "T1", "T2", "TakerFeeR", "Why",
]
REJECT_COLS = [
    "Date", "Time", "OpenTS", "Symbol", "Side", "Score", "Action", "Why",
    "Entry", "SL", "SL%", "T1", "T2", "Status", "ExitTime", "Exit", "Gross_Pct",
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


def update_open_trades(ticker_map: dict, now_dt: datetime):
    """Manage open position: book 50% at T1 (+0.8R), slide SL to Entry, runner to T2 (+2.0R)."""
    trades = read_csv_rows(TRADES_FILE)
    if not trades:
        return
    now_ts = time.time()
    changed = False
    fee_rate = eff_taker_fee_pct() / 100.0

    for t in trades:
        if t.get("Status") not in ("OPEN", "PARTIAL_OPEN"):
            continue
        tk = ticker_map.get(t["Symbol"])
        if not tk:
            continue
        side = t["Side"]
        mkt_px = tk["Bid"] if side == "LONG" else tk["Ask"]
        if mkt_px <= 0:
            continue

        entry = to_float(t["Entry"])
        orig_sl = to_float(t["SL"])
        active_sl = to_float(t.get("ActiveSL"), orig_sl)
        t1 = to_float(t["T1"])
        t2 = to_float(t.get("T2"))
        be_lock = to_float(t.get("BELock"), entry)
        cval = to_float(t.get("ContractVal"), 1.0)
        total_cts = to_int(t.get("Contracts"), 0)
        qty1 = to_int(t.get("Qty1"), 0)
        qty2 = to_int(t.get("Qty2"), total_cts)
        init_risk = to_float(t.get("Risk_USD"), abs(entry - orig_sl) * cval * total_cts)
        scaled_out = str(t.get("ScaledOut", "NO")).upper() == "YES"
        part_net = to_float(t.get("PartialNet_USD"), 0.0)
        part_fee = to_float(t.get("PartialFee_USD"), 0.0)
        open_ts = to_float(t.get("OpenTS"), now_ts)
        held_hrs = (now_ts - open_ts) / 3600.0

        # 1. Conservative check: Active SL hit first
        sl_hit = (mkt_px <= active_sl) if side == "LONG" else (mkt_px >= active_sl)
        if sl_hit:
            rem_cts = qty2 if scaled_out else total_cts
            qty_rem = rem_cts * cval
            gross_rem = (mkt_px - entry) * qty_rem if side == "LONG" else (entry - mkt_px) * qty_rem
            fee_rem = (entry + mkt_px) * qty_rem * fee_rate
            total_fee = round(part_fee + fee_rem, 2)
            total_net = round(part_net + (gross_rem - fee_rem), 2)
            r_mult = round(total_net / init_risk, 3) if init_risk > 0 else 0.0

            if scaled_out:
                status = "PART+BE"
            elif abs(active_sl - be_lock) < 1e-12 and abs(active_sl - orig_sl) > 1e-12:
                status = "BE"
            else:
                status = "SL"

            t.update({
                "Status": status,
                "ExitTime": now_dt.strftime("%H:%M"),
                "Exit": mkt_px,
                "Fee_USD": total_fee,
                "Net_USD": total_net,
                "R_Mult": r_mult,
            })
            changed = True
            new_bal = get_current_balance(trades)
            exit_msg = (
                f"CRYPTO High-Prob v3.4 EXIT [{status}] {t['Symbol']} {side} @ {fmt_price(mkt_px)} | "
                f"Net ${total_net:+.2f} ({r_mult:+.2f}R) | Fee ${total_fee:.2f}"
                f"{' (+GST)' if INCLUDE_GST else ''} | Wallet: ${new_bal:.2f} ({now_dt.strftime('%H:%M IST')})"
            )
            print(exit_msg)
            send_all_alerts(
                subject=f"Crypto High-Prob v3.4 Exit [{status}] {t['Symbol']} {side}",
                message=exit_msg,
                sms_text=f"CRYPTO EXIT [{status}] {t['Symbol']} {side} @{fmt_price(mkt_px)} Net ${total_net:+.2f} Bal:${new_bal:.0f}",
            )
            continue

        # 2. Check T2 Runner Target (+2.0R)
        t2_hit = (t2 > 0) and ((mkt_px >= t2) if side == "LONG" else (mkt_px <= t2))
        if t2_hit:
            if not scaled_out and qty1 > 0:
                q1_val = qty1 * cval
                g1 = (t1 - entry) * q1_val if side == "LONG" else (entry - t1) * q1_val
                f1 = (entry + t1) * q1_val * fee_rate
                part_net = round(g1 - f1, 2)
                part_fee = round(f1, 2)
                scaled_out = True
                t["ScaledOut"] = "YES"
                t["PartialTime"] = now_dt.strftime("%H:%M")
                t["PartialNet_USD"] = part_net
                t["PartialFee_USD"] = part_fee

            rem_cts = qty2 if scaled_out else total_cts
            qty_rem = rem_cts * cval
            gross_rem = (t2 - entry) * qty_rem if side == "LONG" else (entry - t2) * qty_rem
            fee_rem = (entry + t2) * qty_rem * fee_rate
            total_fee = round(part_fee + fee_rem, 2)
            total_net = round(part_net + (gross_rem - fee_rem), 2)
            r_mult = round(total_net / init_risk, 3) if init_risk > 0 else 0.0
            status = "PART+T2" if scaled_out else "T2"

            t.update({
                "Status": status,
                "ExitTime": now_dt.strftime("%H:%M"),
                "Exit": t2,
                "Fee_USD": total_fee,
                "Net_USD": total_net,
                "R_Mult": r_mult,
            })
            changed = True
            new_bal = get_current_balance(trades)
            exit_msg = (
                f"CRYPTO High-Prob v3.4 TARGET [{status}] {t['Symbol']} {side} @ {fmt_price(t2)} | "
                f"Net ${total_net:+.2f} ({r_mult:+.2f}R) | Fee ${total_fee:.2f}"
                f"{' (+GST)' if INCLUDE_GST else ''} | Wallet: ${new_bal:.2f} ({now_dt.strftime('%H:%M IST')})"
            )
            print(exit_msg)
            send_all_alerts(
                subject=f"Crypto High-Prob v3.4 Target [{status}] {t['Symbol']} {side}",
                message=exit_msg,
                sms_text=f"CRYPTO TARGET [{status}] {t['Symbol']} {side} @{fmt_price(t2)} Net ${total_net:+.2f} Bal:${new_bal:.0f}",
            )
            continue

        # 3. Check T1 Partial Trigger (+0.8R) -> Book 50% & slide SL to Entry
        t1_hit = (not scaled_out) and (t1 > 0) and ((mkt_px >= t1) if side == "LONG" else (mkt_px <= t1))
        if t1_hit:
            if qty1 > 0:
                q1_val = qty1 * cval
                g1 = (t1 - entry) * q1_val if side == "LONG" else (entry - t1) * q1_val
                f1 = (entry + t1) * q1_val * fee_rate
                part_net = round(g1 - f1, 2)
                part_fee = round(f1, 2)
                t.update({
                    "ScaledOut": "YES",
                    "PartialTime": now_dt.strftime("%H:%M"),
                    "PartialNet_USD": part_net,
                    "PartialFee_USD": part_fee,
                    "ActiveSL": be_lock,
                    "Status": "PARTIAL_OPEN",
                })
                changed = True
                p_msg = (
                    f"CRYPTO High-Prob v3.4 T1 PARTIAL [+{T1_PARTIAL_RR:.1f}R] {t['Symbol']} {side} @ {fmt_price(t1)}\n"
                    f"ACTION: Book 50% ({qty1} cts, locked ${part_net:+.2f} net) -> MOVE SL TO ENTRY {fmt_price(be_lock)}\n"
                    f"Runner: {qty2} cts targeting T2 {fmt_price(t2)} (+{T2_RUNNER_RR:.1f}R) | ({now_dt.strftime('%H:%M IST')})"
                )
                print(p_msg)
                send_all_alerts(
                    subject=f"Crypto High-Prob v3.4 T1 Partial (+{T1_PARTIAL_RR:.1f}R) {t['Symbol']} -> Move SL to BE",
                    message=p_msg,
                    sms_text=(
                        f"T1 HIT {t['Symbol']} {side} @{fmt_price(t1)}: Book {qty1} cts (+${part_net:.2f}), "
                        f"MOVE SL TO {fmt_price(be_lock)}, run {qty2} cts -> {fmt_price(t2)}"
                    ),
                )
                scaled_out = True
                active_sl = be_lock
            elif abs(active_sl - be_lock) > 1e-12:
                t["ActiveSL"] = be_lock
                changed = True
                be_msg = (
                    f"CRYPTO High-Prob v3.4 BE MOVE [+{T1_PARTIAL_RR:.1f}R] {t['Symbol']} {side} (1 ct) -> "
                    f"MOVE SL TO ENTRY {fmt_price(be_lock)} | T2 {fmt_price(t2)}"
                )
                print(be_msg)
                send_all_alerts(
                    subject=f"Crypto High-Prob v3.4 Move SL to BE: {t['Symbol']}",
                    message=be_msg,
                    sms_text=be_msg,
                )

        # 4. Auto 8-hour TIME exit
        if held_hrs >= MAX_HOLD_HOURS:
            rem_cts = qty2 if scaled_out else total_cts
            qty_rem = rem_cts * cval
            gross_rem = (mkt_px - entry) * qty_rem if side == "LONG" else (entry - mkt_px) * qty_rem
            fee_rem = (entry + mkt_px) * qty_rem * fee_rate
            total_fee = round(part_fee + fee_rem, 2)
            total_net = round(part_net + (gross_rem - fee_rem), 2)
            r_mult = round(total_net / init_risk, 3) if init_risk > 0 else 0.0
            status = "PART+TIME" if scaled_out else "TIME"

            t.update({
                "Status": status,
                "ExitTime": now_dt.strftime("%H:%M"),
                "Exit": mkt_px,
                "Fee_USD": total_fee,
                "Net_USD": total_net,
                "R_Mult": r_mult,
            })
            changed = True
            new_bal = get_current_balance(trades)
            exit_msg = (
                f"CRYPTO High-Prob v3.4 EXIT [{status} {MAX_HOLD_HOURS:.0f}h] {t['Symbol']} {side} @ {fmt_price(mkt_px)} | "
                f"Net ${total_net:+.2f} ({r_mult:+.2f}R) | Fee ${total_fee:.2f}"
                f"{' (+GST)' if INCLUDE_GST else ''} | Wallet: ${new_bal:.2f} ({now_dt.strftime('%H:%M IST')})"
            )
            print(exit_msg)
            send_all_alerts(
                subject=f"Crypto High-Prob v3.4 Time Exit [{status}] {t['Symbol']} {side}",
                message=exit_msg,
                sms_text=f"CRYPTO TIME EXIT [{status}] {t['Symbol']} {side} @{fmt_price(mkt_px)} Net ${total_net:+.2f} Bal:${new_bal:.0f}",
            )

    if changed:
        write_csv_rows(TRADES_FILE, TRADE_COLS, trades)


def update_rejects(ticker_map: dict, now_dt: datetime):
    rejects = read_csv_rows(REJECTS_FILE)
    if not rejects:
        return
    now_ts = time.time()
    changed = False
    for r in rejects:
        if r.get("Status") != "OPEN":
            continue
        tk = ticker_map.get(r["Symbol"])
        if not tk:
            continue
        side = r["Side"]
        exit_px = tk["Bid"] if side == "LONG" else tk["Ask"]
        if exit_px <= 0:
            continue
        entry = to_float(r["Entry"])
        sl = to_float(r["SL"])
        t2 = to_float(r.get("T2"), to_float(r.get("T1")))
        open_ts = to_float(r.get("OpenTS"), now_ts)
        held_hrs = (now_ts - open_ts) / 3600.0

        status = None
        if side == "LONG":
            if exit_px <= sl:
                status = "SL"
            elif t2 > 0 and exit_px >= t2:
                status, exit_px = "T2", t2
        else:
            if exit_px >= sl:
                status = "SL"
            elif t2 > 0 and exit_px <= t2:
                status, exit_px = "T2", t2
        if not status and held_hrs >= MAX_HOLD_HOURS:
            status = "TIME"
        if not status:
            continue

        pct = ((exit_px - entry) / entry * 100.0) if side == "LONG" else ((entry - exit_px) / entry * 100.0)
        r.update({
            "Status": status,
            "ExitTime": now_dt.strftime("%H:%M"),
            "Exit": exit_px,
            "Gross_Pct": round(pct, 2),
        })
        changed = True

    if changed:
        write_csv_rows(REJECTS_FILE, REJECT_COLS, rejects)


def apply_risk_rules(results: list, now_dt: datetime):
    """Size alerts by 50% wallet @ 10x isolated margin; runs non-stop when caps are set to 0."""
    trades = read_csv_rows(TRADES_FILE)
    today = now_dt.strftime("%Y-%m-%d")
    now_ts = int(time.time())

    for r in sorted(results, key=lambda x: -x["Score"]):
        if r["Action"] not in ("LONG NOW", "SHORT NOW"):
            continue

        open_all = [t for t in trades if t.get("Status") in ("OPEN", "PARTIAL_OPEN")]
        todays = [t for t in trades if t.get("Date") == today]
        closed_today = [t for t in todays if t.get("Status") not in ("OPEN", "PARTIAL_OPEN")]

        wallet_bal = STARTING_BALANCE_USD if USE_FIXED_REF_WALLET else get_current_balance(trades)
        realised_today = sum(to_float(t.get("Net_USD")) for t in closed_today)
        day_start_bal = max(1.0, wallet_bal - realised_today)
        daily_loss_cap_usd = day_start_bal * (MAX_DAILY_LOSS_PCT / 100.0)

        open_risk = 0.0
        for t in todays:
            if t.get("Status") == "OPEN":
                open_risk += (
                    abs(to_float(t["Entry"]) - to_float(t.get("ActiveSL", t["SL"])))
                    * to_float(t["ContractVal"], 1.0)
                    * to_int(t["Contracts"])
                )

        # Size by 50% of wallet balance at 10x isolated leverage
        margin_usd = round(wallet_bal * MARGIN_ALLOC_PCT, 2)
        target_notional = margin_usd * LEVERAGE
        cval = to_float(r.get("ContractVal"), 1.0)
        contract_notional = r["Entry"] * cval
        contracts = int((target_notional + 1e-9) // contract_notional) if contract_notional > 0 else 0
        risk_per_contract = abs(r["Entry"] - r["SL"]) * cval
        new_risk_usd = round(contracts * risk_per_contract, 2)

        if any(t["Symbol"] == r["Symbol"] for t in open_all):
            r["Action"] = "ALREADY OPEN"
        elif MAX_OPEN_TRADES > 0 and len(open_all) >= MAX_OPEN_TRADES:
            r["Action"] = f"MAX OPEN ({MAX_OPEN_TRADES})"
        elif wallet_bal < 20.0:
            r["Action"] = "LOW BALANCE"
        elif MAX_TRADES_PER_DAY > 0 and len(todays) >= MAX_TRADES_PER_DAY:
            r["Action"] = "DAY LIMIT"
        elif contracts < 1:
            r["Action"] = "MIN LOT TOO BIG"
        elif MAX_DAILY_LOSS_PCT > 0 and (-realised_today + open_risk + new_risk_usd > daily_loss_cap_usd + 1e-6):
            r["Action"] = "DAY LOSS LIMIT"
        else:
            qty1, qty2 = split_contracts(contracts)
            actual_notional = round(contracts * contract_notional, 2)
            actual_margin = round(actual_notional / max(1, LEVERAGE), 2)
            risk_pct = round((new_risk_usd / wallet_bal) * 100.0, 2) if wallet_bal > 0 else 0.0

            r.update({
                "Wallet_USD": wallet_bal,
                "Margin_USD": actual_margin,
                "Leverage": LEVERAGE,
                "Notional_USD": actual_notional,
                "Contracts": contracts,
                "Qty1": qty1,
                "Qty2": qty2,
                "Risk_USD": new_risk_usd,
                "Risk_Pct": risk_pct,
            })
            trades.append({
                "Date": today,
                "Time": now_dt.strftime("%H:%M"),
                "OpenTS": now_ts,
                "Symbol": r["Symbol"],
                "Side": r["Side"],
                "Score": r["Score"],
                "ContractVal": cval,
                "Wallet_USD": wallet_bal,
                "Margin_USD": actual_margin,
                "Leverage": LEVERAGE,
                "Notional_USD": actual_notional,
                "Contracts": contracts,
                "Qty1": qty1,
                "Qty2": qty2,
                "Risk_USD": new_risk_usd,
                "Risk_Pct": risk_pct,
                "Entry": r["Entry"],
                "SL": r["SL"],
                "ActiveSL": r["SL"],
                "EstLiq": r["EstLiq"],
                "T1": r["T1"],
                "T2": r["T2"],
                "BELock": r["BELock"],
                "ScaledOut": "NO",
                "PartialTime": "",
                "PartialNet_USD": "",
                "PartialFee_USD": "",
                "Status": "OPEN",
                "ExitTime": "",
                "Exit": "",
                "Fee_USD": "",
                "Net_USD": "",
                "R_Mult": "",
            })
            write_csv_rows(TRADES_FILE, TRADE_COLS, trades)


def log_signals(results: list, now_dt: datetime):
    new = not os.path.exists(SIGNALS_FILE)
    with open(SIGNALS_FILE, "a", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=SIGNAL_COLS, extrasaction="ignore")
        if new:
            w.writeheader()
        for r in results:
            w.writerow({**r, "Date": now_dt.strftime("%Y-%m-%d"), "Time": now_dt.strftime("%H:%M")})


def add_rejects(results: list, now_dt: datetime):
    rejects = read_csv_rows(REJECTS_FILE)
    today = now_dt.strftime("%Y-%m-%d")
    now_ts = int(time.time())
    seen = {(t["Symbol"], t["Side"]) for t in rejects if t["Date"] == today}
    added = False
    for r in results:
        if r["Action"] in ("LONG NOW", "SHORT NOW", "ALREADY OPEN") or str(r["Action"]).startswith("MAX OPEN"):
            continue
        if r["Entry"] <= 0 or (r["Symbol"], r["Side"]) in seen:
            continue
        rejects.append({
            **r,
            "Date": today,
            "Time": now_dt.strftime("%H:%M"),
            "OpenTS": now_ts,
            "Why": r["Why"] or r["Action"],
            "Status": "OPEN",
            "ExitTime": "",
            "Exit": "",
            "Gross_Pct": "",
        })
        seen.add((r["Symbol"], r["Side"]))
        added = True
    if added:
        write_csv_rows(REJECTS_FILE, REJECT_COLS, rejects)


def print_mobile_cards(title: str, items: list):
    print("\n" + "=" * 54)
    print(f" {title}")
    print("=" * 54)
    if not items:
        print(" None qualified.")
        return

    for r in items:
        hot = r["Action"] in ("LONG NOW", "SHORT NOW")
        tag = f">>> {r['Action']} <<<" if hot else f"[{r['Action']}]"
        spr_txt = f"{r['Spread%']}%" if r["Spread%"] != "N/A" else "N/A"

        print(f"{tag} {r['Symbol']} | Sc:{r['Score']} | BTC:{r['BTCAlign']}")
        if r.get("Why"):
            print(f" Why: {r['Why']}")
        print(f" HTF: 4H={r['Trend4H']} 1H={r['Trend1H']} ({r['HTFAlign']}) | Wall:{r['HTFWall']} ({r['HTFRun%']}%)")
        print(f" Px:{fmt_price(r['Price'])} (UTC:{r['OpenChg%']:+.2f}%) POC:{fmt_price(r['POC'])} Rng:{r['Rng']:.2f}")
        print(f" CHOP:{r['CHOP']} Sqz:{r['Squeeze']} BOS:{r['BOS']} Wick:{r['RejWick%']}% | VWAP:{r['VWAP_ATR']:+.1f}ATR")
        print(f" OI:{r['OIQuad']} (${r['OI_M']}M {r['OI_d%']:+.2f}%) | Fund:{r['Funding%']:+.4f}% Bas:{r['Basis%']:+.3f}% Spr:{spr_txt}")
        if r.get("Contracts"):
            split_txt = f"Book {r['Qty1']}@T1 + Run {r['Qty2']}@T2" if r.get("Qty1", 0) > 0 else "1 ct (BE@T1 -> T2)"
            print(
                f" Margin: ${r['Margin_USD']:.2f} ({int(MARGIN_ALLOC_PCT*100)}% of ${r['Wallet_USD']:.2f}) @ {r['Leverage']}x Iso "
                f"| Notional: ${r['Notional_USD']:.0f}"
            )
            print(f" Qty:{r['Contracts']} cts ({split_txt}) | SL Risk: ${r['Risk_USD']:.2f} ({r['Risk_Pct']:.1f}% of wallet)")
        print(
            f" MKT ENTRY:{fmt_price(r['Entry'])} (~{r['TakerFeeR']:.2f}R RT fee) | "
            f"SL({r['SLMode']}):{fmt_price(r['SL'])} ({r['SL%']}%) | ~Liq:{fmt_price(r['EstLiq'])}"
        )
        print(f" T1(+{T1_PARTIAL_RR:.1f}R 50%+BE):{fmt_price(r['T1'])} | T2(+{T2_RUNNER_RR:.1f}R):{fmt_price(r['T2'])} | Hold:{MAX_HOLD_HOURS:.0f}h")
        print("-" * 54)


def save_snapshot_csv(results: list, now_dt: datetime) -> str:
    fname = f"crypto_high_prob_scan_{now_dt.strftime('%Y%m%d_%H%M')}.csv"
    cols = [
        "Action", "Score", "Side", "BTCAlign", "Trend4H", "Trend1H", "HTFAlign",
        "HTFWall", "HTFRun%", "Symbol", "Price", "OpenChg%", "Chg24h%", "RS",
        "CHOP", "Squeeze", "BOS", "RejWick%", "POC", "Rng", "VWAP_ATR", "ATR%",
        "VolRatio", "Turnover_M", "OI_M", "OI_d%", "OIQuad", "Funding%", "Basis%",
        "Spread%", "LiqNote", "Why", "SLMode", "Entry", "SL", "SL%", "EstLiq", "T1", "T2", "TakerFeeR",
    ]
    write_csv_rows(os.path.join(WORK_DIR, fname), cols, results)
    return fname


def run_once(save_snapshot: bool = True):
    now_dt = now_ist()
    utc_now = now_utc()
    utc_day_start = int(datetime(utc_now.year, utc_now.month, utc_now.day, tzinfo=UTC).timestamp())
    ts = now_dt.strftime("%H:%M:%S IST")
    in_session = is_within_session(now_dt)
    prev_coins, elapsed = load_prev_state()

    if prev_coins:
        state_msg = f"2-Scan ACTIVE (vs {elapsed:.1f}m ago)"
    elif 0 <= elapsed < MIN_CONFIRM_MINS:
        state_msg = f"Wait >= {int(MIN_CONFIRM_MINS)}m for confirm"
    else:
        state_msg = "Scan 1/2 baseline"

    gst_lbl = "+18%GST" if INCLUDE_GST else "noGST"
    cur_bal = STARTING_BALANCE_USD if USE_FIXED_REF_WALLET else get_current_balance(read_csv_rows(TRADES_FILE))
    print(
        f"\n[{ts}] High-Prob v3.4 (NON-STOP | 50%@{LEVERAGE}x | 6_SCALE50_0.8R_2R) | {state_msg}\n"
        f"Ref Wallet: ${cur_bal:.2f} (50% Margin: ${cur_bal*MARGIN_ALLOC_PCT:.2f} -> ${cur_bal*MARGIN_ALLOC_PCT*LEVERAGE:.0f} Notional) | "
        f"SL Band: {MIN_SL_PCT:.2f}%-{MAX_SL_PCT:.2f}% | T1:+{T1_PARTIAL_RR:.1f}R T2:+{T2_RUNNER_RR:.1f}R | "
        f"Fee:{eff_taker_fee_pct():.3f}%/side ({gst_lbl})"
    )
    print("Fetching Delta Exchange India perpetuals (15m + 1H + 4H structure)...")

    products = fetch_perp_products()
    raw_tickers = fetch_perp_tickers()
    tickers = []
    ticker_map = {}
    for raw in raw_tickers:
        tk = extract_ticker_metrics(raw)
        sym = tk["Symbol"]
        if not sym or sym not in products or tk["Price"] <= 0:
            continue
        ticker_map[sym] = tk
        tickers.append(tk)

    update_open_trades(ticker_map, now_dt)
    update_rejects(ticker_map, now_dt)

    if not tickers:
        print("[Error] No perpetual tickers returned.")
        return

    open_after_upd = [t for t in read_csv_rows(TRADES_FILE) if t.get("Status") in ("OPEN", "PARTIAL_OPEN")]
    if open_after_upd:
        print(f"[Tracked Active Signals: {len(open_after_upd)} — scanning all other coins non-stop]")
        for ot in open_after_upd:
            print(
                f"  -> {ot['Symbol']} {ot['Side']} ({ot['Status']}) | "
                f"Entry:{ot['Entry']} ActiveSL:{ot.get('ActiveSL', ot['SL'])} TP1:{ot['T1']} TP2:{ot['T2']}"
            )

    # Always fetch BTCUSD as macro bias & 15m shock benchmark
    btc_info = None
    btc_tk = ticker_map.get("BTCUSD")
    btc_cache = {}
    if btc_tk:
        try:
            btc_15m = fetch_candles("BTCUSD", "15m", lookback_hours=30)
            btc_1h = fetch_candles("BTCUSD", "1h", lookback_hours=72)
            btc_4h = fetch_candles("BTCUSD", "4h", lookback_hours=240)
            btc_cm = compute_candle_metrics(btc_15m, btc_tk["Price"], utc_day_start)
            if btc_cm:
                reg = classify_btc_regime(btc_cm["open_chg_pct"], btc_cm)
                btc_htf4 = analyze_htf_trend(btc_4h, btc_tk["Price"])
                btc_htf1 = analyze_htf_trend(btc_1h, btc_tk["Price"])
                btc_info = {
                    "price": btc_tk["Price"],
                    "open_chg_pct": btc_cm["open_chg_pct"],
                    "chg_24h": btc_tk["Chg24h%"],
                    "allowed": reg["allowed"],
                    "regime": reg["regime"],
                    "shock": reg["shock"],
                    "trend_4h": btc_htf4["trend"],
                    "trend_1h": btc_htf1["trend"],
                }
                btc_cache = {
                    "cm": btc_cm,
                    "htf4": btc_htf4,
                    "htf1": btc_htf1,
                    "pdh_pdl": extract_pdh_pdl(btc_1h, btc_4h, utc_day_start),
                }
        except Exception as exc:
            print(f"[Warn] BTC benchmark fetch failed: {exc}")

    if btc_info:
        shock_txt = f" | SHOCK:{btc_info['shock']}" if btc_info["shock"] != "NONE" else ""
        print(
            f"BTCUSD (Benchmark): ${btc_info['price']:.1f} | UTC:{btc_info['open_chg_pct']:+.2f}% "
            f"-> {btc_info['regime']} | 4H:{btc_info['trend_4h']} 1H:{btc_info['trend_1h']}{shock_txt}"
        )
    else:
        print("[Warn] BTCUSD benchmark unavailable: triggers blocked")

    # Select Top 30-35 pure liquid crypto altcoins strictly inside the Top 50 by turnover
    liquid = [
        t for t in tickers
        if t["Turnover_USD"] >= MIN_TURNOVER_USD and t["OI_USD"] >= MIN_OI_USD
    ]
    liquid.sort(key=lambda x: x["Turnover_USD"], reverse=True)
    raw_pool = liquid[:TOP_N_RAW_LIQUID_POOL]

    candidates = []
    skipped_rwa, skipped_maj = [], []
    for tk in raw_pool:
        sym = tk["Symbol"]
        reason = is_excluded_symbol(sym, products.get(sym))
        if reason == "RWA_PROXY":
            skipped_rwa.append(sym)
        elif reason in ("MAJOR_SKIPPED", "EXCLUDED_SYMBOL"):
            skipped_maj.append(sym)
        else:
            candidates.append(tk)
            if len(candidates) >= MAX_ALT_CANDIDATES:
                break
    # Always ensure BTCUSD, ETHUSD, SOLUSD, XRPUSD are present if live & liquid
    cand_syms = {c["Symbol"] for c in candidates}
    for maj_sym in ("BTCUSD", "ETHUSD", "SOLUSD", "XRPUSD"):
        if not SKIP_MAJORS and maj_sym not in cand_syms and maj_sym in ticker_map:
            candidates.insert(0, ticker_map[maj_sym])
            cand_syms.add(maj_sym)

    print(
        f"Liquid (>=$500k Vol & >=$100k OI): {len(liquid)} | Raw Top Pool: {len(raw_pool)} | "
        f"Scanning {len(candidates)} coins (BTC/ETH/SOL/XRP + Top Alts) (skipped majors={len(skipped_maj)}, RWAs={len(skipped_rwa)})"
    )

    results = []
    for idx, tk in enumerate(candidates, 1):
        sym = tk["Symbol"]
        try:
            if sym == "BTCUSD" and btc_cache:
                cm, htf4, htf1 = btc_cache["cm"], btc_cache["htf4"], btc_cache["htf1"]
                pdh, pdl = btc_cache["pdh_pdl"]
            else:
                c15 = fetch_candles(sym, "15m", lookback_hours=30)
                cm = compute_candle_metrics(c15, tk["Price"], utc_day_start)
                if not cm or abs(cm["open_chg_pct"]) < MIN_ABS_MOVE_PCT:
                    time.sleep(REQUEST_DELAY_SEC)
                    continue
                time.sleep(REQUEST_DELAY_SEC)
                c1h = fetch_candles(sym, "1h", lookback_hours=72)
                time.sleep(REQUEST_DELAY_SEC)
                c4h = fetch_candles(sym, "4h", lookback_hours=240)
                htf4 = analyze_htf_trend(c4h, tk["Price"])
                htf1 = analyze_htf_trend(c1h, tk["Price"])
                pdh, pdl = extract_pdh_pdl(c1h, c4h, utc_day_start)

            scored = score_and_build_order(
                tk, cm, htf4, htf1, pdh, pdl, products[sym], btc_info, prev_coins, in_session
            )
            if scored and scored["Score"] >= MIN_SCORE_TO_SHOW:
                results.append(scored)
        except Exception as exc:
            print(f"  [Warn] {sym}: {exc}")
        if idx % 5 == 0:
            print(f"  ...checked {idx}/{len(candidates)}")
        time.sleep(REQUEST_DELAY_SEC)

    if not results:
        print("No high-conviction crypto alt setups right now.")
        return

    if not (0 <= elapsed < MIN_CONFIRM_MINS):
        save_current_state(results)

    apply_risk_rules(results, now_dt)
    if in_session:
        log_signals(results, now_dt)
        add_rejects(results, now_dt)

    action_rank = {
        "LONG NOW": 0, "SHORT NOW": 0,
        "WATCH 1/2": 1, "HOLD/FLAT": 2, f"MAX OPEN ({MAX_OPEN_TRADES})": 3,
        "OUT OF SESSION": 4, "BTC SHOCK": 5, "AGAINST BTC": 6, "AGAINST HTF": 7,
        "NEAR HTF LEVEL": 8, "CHOPPY": 9, "WICK REJECT": 10,
        "TIGHT SL": 11, "WIDE SL": 12, "CROWDED FUND": 13, "ILLIQUID": 14, "SKIP": 15,
    }
    results.sort(key=lambda r: (action_rank.get(r["Action"], 16), -r["Score"]))

    print_mobile_cards("BULLISH CRYPTO ALTS (LONG)", [r for r in results if r["Side"] == "LONG"][:5])
    print_mobile_cards("BEARISH CRYPTO ALTS (SHORT)", [r for r in results if r["Side"] == "SHORT"][:5])

    triggers = [r for r in results if r["Action"] in ("LONG NOW", "SHORT NOW")]
    if triggers:
        print("\a")
        btc_hdr = f"BTC {btc_info['open_chg_pct']:+.2f}% ({btc_info['regime']})" if btc_info else "BTC N/A"
        alert_lines = [f"HIGH-PROB TRADE ALERT ({ts}) | {btc_hdr}"]
        sms_lines = []
        subj_syms = []
        print("\n*** HIGH-PROBABILITY TRADE SIGNAL ***")
        for r in triggers:
            tier_tag = "MAJOR" if r["Symbol"] in MAJOR_SYMBOLS else "ALT"
            split_txt = (
                f"Book {r['Qty1']} cts @ TP1, run {r['Qty2']} cts -> TP2"
                if r.get("Qty1", 0) > 0
                else "Move SL to Entry @ TP1, target TP2"
            )
            line = (
                f"{r['Action']} | {r['Symbol']} [{tier_tag}] | Score: {r['Score']}/100\n"
                f"ENTRY (Market): {fmt_price(r['Entry'])}\n"
                f"SL:  {fmt_price(r['SL'])} ({r['SL%']}% | Risk ${r['Risk_USD']:.2f} / {r['Risk_Pct']:.1f}% wallet)\n"
                f"TP1: {fmt_price(r['T1'])} (+{T1_PARTIAL_RR:.1f}R -> Book 50% & Move SL to Entry)\n"
                f"TP2: {fmt_price(r['T2'])} (+{T2_RUNNER_RR:.1f}R -> Close remaining 50%)\n"
                f"Size: {r['Contracts']} cts ({split_txt})\n"
                f"Margin: ${r['Margin_USD']:.2f} (50% of ${r['Wallet_USD']:.2f}) @ {r['Leverage']}x Iso | ~Liq: {fmt_price(r['EstLiq'])} | Hold: {MAX_HOLD_HOURS:.0f}h"
            )
            print(line)
            alert_lines.append(line)
            sms_lines.append(
                f"{r['Action']} {r['Symbol']} ENTRY:{fmt_price(r['Entry'])} "
                f"SL:{fmt_price(r['SL'])} TP1(50%):{fmt_price(r['T1'])} TP2:{fmt_price(r['T2'])} "
                f"Qty:{r['Contracts']} ({LEVERAGE}xM:${r['Margin_USD']:.0f})"
            )
            subj_syms.append(f"{r['Side']} {r['Symbol']}")

        subject = "Crypto High-Prob v3.4 Alert: " + ", ".join(subj_syms[:3])
        sms_body = f"DELTA High-Prob v3.4 ({now_dt.strftime('%H:%M')}): " + " | ".join(sms_lines)
        send_all_alerts(subject=subject, message="\n\n".join(alert_lines), sms_text=sms_body)

    if save_snapshot:
        fname = save_snapshot_csv(results, now_dt)
        print(f"\nSaved: {fname}")


def run_test_alerts():
    ts = now_ist().strftime("%d-%b-%Y %H:%M:%S IST")
    btc_line = "Delta API check skipped"
    try:
        raw_tickers = fetch_perp_tickers()
        btc_raw = next(
            (t for t in raw_tickers if str(t.get("symbol", "")).strip().upper() == "BTCUSD"),
            None,
        )
        if btc_raw:
            tk = extract_ticker_metrics(btc_raw)
            btc_line = f"Delta API OK | BTCUSD: ${tk['Price']:.1f} ({tk['Chg24h%']:+.2f}%)"
        else:
            btc_line = f"Delta API OK | {len(raw_tickers)} live perps"
    except Exception as exc:
        btc_line = f"Delta API WARN ({exc})"

    cur_bal = STARTING_BALANCE_USD if USE_FIXED_REF_WALLET else get_current_balance(read_csv_rows(TRADES_FILE))
    msg = (
        f"CRYPTO PERP High-Prob v3.4 CLOUD TEST ({ts})\n"
        f"{btc_line}\n"
        f"Mode: NON-STOP ALERTS (No Cap) | 50% Margin (${cur_bal*MARGIN_ALLOC_PCT:.0f} of ${cur_bal:.0f}) @ {LEVERAGE}x Iso | BTC/ETH/SOL/XRP + Top {MAX_ALT_CANDIDATES} Alts\n"
        f"SL Band: {MIN_SL_PCT:.2f}%-{MAX_SL_PCT:.2f}% | TP1:+{T1_PARTIAL_RR:.1f}R(50%+BE) | TP2:+{T2_RUNNER_RR:.1f}R | Hold:{MAX_HOLD_HOURS:.0f}h"
    )
    sms_msg = f"CRYPTO High-Prob v3.4 TEST ({now_ist().strftime('%H:%M IST')}) | NON-STOP 50%@{LEVERAGE}x | {btc_line}"
    print(msg)

    status = send_all_alerts(
        subject="Crypto Perp High-Prob v3.4 Cloud Test (NON-STOP | 50% @ 10x)",
        message=msg,
        sms_text=sms_msg,
        verbose=True,
        bypass_quiet=True,
    )
    print(
        f"Channel Status -> Telegram: {status['telegram']} | "
        f"Email: {status['email']} | SMS: {status['sms']}"
    )

    failures = []
    if status["telegram"] != "OK":
        failures.append("Telegram (check TELEGRAM_BOT_TOKEN & TELEGRAM_CHAT_ID)")
    if status["email"] == "FAILED":
        failures.append("Email (check BREVO_API_KEY & ALERT_EMAIL)")
    if status["sms"] == "FAILED":
        failures.append("SMS (check SMSGATE_USER, SMSGATE_PASS & ALERT_PHONE)")
    if failures:
        raise RuntimeError("Alert channel test failed: " + "; ".join(failures))


def wait_and_monitor(mins: int):
    next_scan = time.time() + mins * 60
    tick = 0
    while time.time() < next_scan:
        time.sleep(max(1.0, min(EXIT_CHECK_MINS * 60, next_scan - time.time())))
        tick += 1
        if time.time() >= next_scan:
            break
        has_trades = any(t.get("Status") in ("OPEN", "PARTIAL_OPEN") for t in read_csv_rows(TRADES_FILE))
        check_rejects = (tick * EXIT_CHECK_MINS) % REJECT_CHECK_MINS == 0 and any(
            t.get("Status") == "OPEN" for t in read_csv_rows(REJECTS_FILE)
        )
        if not (has_trades or check_rejects):
            continue
        try:
            raw_tickers = fetch_perp_tickers()
            tmap = {}
            for raw in raw_tickers:
                tk = extract_ticker_metrics(raw)
                if tk["Symbol"]:
                    tmap[tk["Symbol"]] = tk
            now_dt = now_ist()
            if has_trades:
                update_open_trades(tmap, now_dt)
            if check_rejects:
                update_rejects(tmap, now_dt)
        except Exception as exc:
            print(f"[Warn] Exit monitor error: {exc}")


def loop_mode(mins: int, save_snapshot: bool = True):
    while True:
        try:
            run_once(save_snapshot=save_snapshot)
        except KeyboardInterrupt:
            print("\nStopped by user.")
            break
        except Exception as exc:
            print(f"\n[Warn] Scan error ({exc}). Retrying next cycle...")
        print(f"\nNext scan in {mins} mins... (Keep terminal/service running)")
        try:
            wait_and_monitor(mins)
        except KeyboardInterrupt:
            print("\nStopped by user.")
            break


def parse_args():
    parser = argparse.ArgumentParser(description="Delta India Crypto Perp Scanner High-Prob v3.4 (NON-STOP | 50% @ 10x | 6_SCALE50_0.8R_2R)")
    parser.add_argument("--once", action="store_true", help="Run a single scan headlessly")
    parser.add_argument("--loop", type=int, metavar="MINS", help="Run headless auto-scan every MINS minutes")
    parser.add_argument("--test-telegram", action="store_true", help="Test Telegram + Email + SMS alerts")
    parser.add_argument("--no-snapshot", action="store_true", help="Skip timestamped snapshot CSVs")
    return parser.parse_args()


def main():
    args = parse_args()
    if args.test_telegram:
        run_test_alerts()
        return
    if args.once:
        run_once(save_snapshot=not args.no_snapshot)
        return
    if args.loop is not None:
        loop_mode(max(1, args.loop), save_snapshot=not args.no_snapshot)
        return

    print("=" * 56)
    print("  DELTA PERP SCANNER High-Prob v3.4 (NON-STOP | 50% @ 10x | SCALE50)")
    print("=" * 56)
    print("[1] Single Scan")
    print("[2] Live Auto-Scan (every 10m)")
    print("[3] Live Auto-Scan (every 5m)")
    print("=" * 56)
    choice = input("Choose 1-3 [Enter = 1]: ").strip() or "1"
    if choice == "2":
        loop_mode(10, save_snapshot=not args.no_snapshot)
    elif choice == "3":
        loop_mode(5, save_snapshot=not args.no_snapshot)
    else:
        run_once(save_snapshot=not args.no_snapshot)


if __name__ == "__main__":
    main()
