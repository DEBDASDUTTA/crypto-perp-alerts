"""Summarise crypto perpetual scanner v2 paper results (Cloud & Local Ready)."""
import argparse
import csv
import os
import sys

BASE = os.path.dirname(os.path.abspath(__file__))
CLOSED = ("SL", "T1", "TIME")
MIN_SAMPLE = 30


def load(name):
    path = os.path.join(BASE, name)
    if not os.path.exists(path):
        return []
    with open(path, newline="", encoding="utf-8-sig") as f:
        return list(csv.DictReader(f))


def num(value, default=None):
    try:
        return float(value)
    except (TypeError, ValueError):
        return default


def key(r):
    return (r.get("Date"), r.get("Time"), r.get("Symbol"), r.get("Side"))


def score_band(r):
    s = num(r.get("Score"))
    if s is None:
        return "unknown"
    return "90-100" if s >= 90 else "80-89" if s >= 80 else "65-79"


def btc_alignment(r):
    align = (r.get("BTCAlign") or "").strip().upper()
    return {
        "WITH": "With BTC",
        "FLAT": "Flat BTC",
        "AGAINST": "Against BTC",
    }.get(align, "unknown")


def htf_alignment(r):
    return (r.get("HTFAlign") or "").strip() or "unknown"


def oi_quadrant(r):
    return (r.get("OIQuad") or "").strip() or "unknown"


def chop_band(r):
    c = num(r.get("CHOP"))
    if c is None:
        return "unknown"
    if c <= 50.0:
        return "Trending (<=50)"
    if c <= 61.8:
        return "Moderate (50-61.8)"
    return "Choppy (>61.8)"


def reasons(r):
    names = {
        "BTC 15m": "BTC 15m shock",
        "against BTC": "against BTC",
        "against HTF": "against 4H/1H trend",
        "near ": "near HTF level",
        "choppy": "choppy 15m",
        "wick rejection": "wick rejection",
        "crowded funding": "crowded funding",
        "score": "low score",
        "range": "weak range position",
        "wrong side of VWAP": "wrong side of VWAP",
        "stretched": "stretched from VWAP",
        "already moved": "moved too far",
        "Spr>": "illiquid",
        "OI<": "illiquid",
        "Vol<": "illiquid",
        "NoBidAsk": "illiquid",
    }
    found = []
    for part in (r.get("Why") or "unknown").split("; "):
        found.append(next((v for k, v in names.items() if part.startswith(k)), part))
    return found


def table(out, title, rows, group):
    groups = {}
    for r in rows:
        labels = group(r)
        for label in labels if isinstance(labels, list) else [labels]:
            groups.setdefault(label, []).append(r)
    out.append(f"\n{title}")
    for label in sorted(groups):
        g = groups[label]
        wins = sum(r["pct"] > 0 for r in g)
        line = (f"  {label:<26} n={len(g):<4} win {100 * wins / len(g):5.1f}%"
                f"  avg {sum(r['pct'] for r in g) / len(g):+6.2f}%")
        if g[0].get("usd_net") is not None:
            line += f"  net ${sum(r['usd_net'] for r in g):+.2f}"
        if len(g) < MIN_SAMPLE:
            line += "  (too few)"
        out.append(line)


def main():
    parser = argparse.ArgumentParser(description="Crypto Perp Scanner v2 Report")
    parser.add_argument("--no-pause", action="store_true", help="Exit without waiting for Enter")
    args = parser.parse_args()

    factors = {key(r): r for r in load("crypto_signals_log.csv")}
    out = []
    for name, title in (
        ("crypto_paper_trades.csv", "CRYPTO PAPER TRADES (signals)"),
        ("crypto_rejected_tracking.csv", "CRYPTO REJECTED SETUPS"),
    ):
        rows, skipped = [], 0
        for r in load(name):
            entry, exit_px = num(r.get("Entry")), num(r.get("Exit"))
            if r.get("Status") not in CLOSED or not entry or exit_px is None:
                skipped += 1
                continue
            r = {**factors.get(key(r), {}), **r}
            if r.get("Side") == "SHORT":
                r["pct"] = (entry - exit_px) / entry * 100.0
            else:
                r["pct"] = (exit_px - entry) / entry * 100.0
            r["usd_net"] = num(r.get("Net_USD"))
            rows.append(r)
        out.append(f"\n===== {title}: {len(rows)} closed, {skipped} open =====")
        if not rows:
            out.append("  No closed results yet.")
            continue
        table(out, "Overall", rows, lambda r: "all")
        table(out, "By score", rows, score_band)
        table(out, "By side", rows, lambda r: r["Side"])
        table(out, "By entry hour (IST)", rows, lambda r: r["Time"].split(":")[0].zfill(2) + ":00")
        table(out, "By BTC alignment", rows, btc_alignment)
        table(out, "By 4H/1H HTF alignment", rows, htf_alignment)
        table(out, "By OI quadrant", rows, oi_quadrant)
        table(out, "By 15m CHOP regime", rows, chop_band)
        table(out, "By exit type", rows, lambda r: r["Status"])
        if name.startswith("crypto_rejected"):
            table(out, "By skip reason", rows, reasons)
    out.append("\nwin% and avg% are before fees. net $ (signals only) is after standard 0.05% taker fee/side (GST excluded).")
    text = "\n".join(out)
    print(text)
    with open(os.path.join(BASE, "crypto_report.txt"), "w", encoding="utf-8") as f:
        f.write(text)

    if not args.no_pause and sys.stdin.isatty():
        input("\nPress Enter to close...")


if __name__ == "__main__":
    main()
