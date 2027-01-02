# =====================================================================
# BIST MASTER OTOMATİK TARAMA SİSTEMİ (GITHUB ACTIONS + GITHUB PAGES)
# 1) DİP TARAMA + EMA SIKIŞMA & RSI (4S)
# 2) DÜŞEN KIRILIMI (1S · 4S · GÜNLÜK · HAFTALIK)
# 3) TD SEQUENTIAL (9-13-9 İDEAL AL & T-AL — GÜNLÜK & HAFTALIK)
# 4) KARMA TARAMA (PULLBACK · SQUEEZE · LİDER RS · AKILLI DİP · VCP · 1G ÜÇLÜ · DİPBOOM)
# =====================================================================

import contextlib
import hashlib
import html
import io
import json
import logging
import os
import re
import time
import warnings
from collections import Counter, defaultdict
from datetime import datetime, timedelta
from typing import Optional
from zoneinfo import ZoneInfo

warnings.filterwarnings("ignore")
logging.getLogger("yfinance").setLevel(logging.CRITICAL)
logging.getLogger("urllib3").setLevel(logging.CRITICAL)

import numpy as np
import pandas as pd
import requests
import yfinance as yf


# =====================================================================
# 1) TÜM STRATEJİ PARAMETRELERİ
# =====================================================================

# --- GENEL VERİ AYARLARI ---
BATCH_SIZE = 60
BATCH_SLEEP_SN = 0.8
USE_DIV_ADJ = True
HARIC_SEMBOLLER = {"ISATR", "ISBTR", "ISKUR", "ALTIN", "DMLKT"}

# --- DÜŞEN KIRILIMI & TD SEQUENTIAL ---
MAX_DIST = 5.0
INCLUDE_RETEST = True
USE_RECYCLE = True
SADECE_KAPANMIS_MUM = False

# --- ANA MOTOR 1: DİP TARAMA (4S) ---
HIZLI_FIBO_PERIYOT = 13
HIZLI_FIBO_SEVIYE = 0.382
ANA_FIBO_PERIYOT = 21
ANA_FIBO_SEVIYE = 0.618
DIP_EMA_PERIYOT = 34
DIP_MAKS_FIBO_FARK_YUZDE = 1.50
DIP_MAKS_FIBO_USTU_YUZDE = 2.00
DIP_RSI_ALT = 45.0
DIP_RSI_UST = 60.0
DIP_1BAR_MAKS_FIBO_USTU_YUZDE = 3.00
DIP_1BAR_RSI_ALT = 45.0
DIP_1BAR_RSI_UST = 65.0

# --- ANA MOTOR 2: EMA SIKIŞMA & RSI (4S) ---
EMA_PERIYOTLARI = (8, 21, 34, 55)
RSI_PERIYOT = 14
RSI_SINYAL_PERIYOT = 9
EMA_MAKS_SIKISMA_YUZDE = 2.00
EMA_MAKS_KIRILIM_UZAK_YUZDE = 2.50
EMA_RSI_ALT = 50.0
EMA_RSI_UST = 65.0
EMA_1BAR_MAKS_UZAK_YUZDE = 3.50
EMA_1BAR_RSI_ALT = 50.0
EMA_1BAR_RSI_UST = 70.0

# --- KARMA TARAMA (4S) & GLOBAL FILTRELER ---
MAKS_AYLIK_GETIRI_YUZDE = 30.0   # Son 1 ayda (21 islem gunu) %30+ yukselenler HICBIR taramada cikmaz
MIN_GUNLUK_ORT_HACIM_TL = 5_000_000  # Tum taramalar icin ortak likidite tabani (20 gun ort. gunluk ciro >= 5M TL)
TOP5_MIN_SKOR = 65               # FATHERPRO ILK10 'ALIM HAZIR' kalite baraji (65 alti IZLEME bandina duser)
ILK10_MIN_SKOR = 55              # FATHERPRO ILK10 genel listeleme baraji (55-64 arasi IZLEME)
ILK10_MAX_ADET = 10              # FATHERPRO ILK10 maksimum hisse sayisi
ILK10_MIN_MEDYAN_CIRO_M = 15.0   # FATHERPRO ILK10 sig tahta kilidi: 20G medyan gunluk ciro >= 15M TL
ILK10_MAX_GUNLUK_PRIM = 5.5      # FATHERPRO ILK10 gunluk kovalama kilidi: > +%5.5 gunluk prim veto edilir
KARMA_MIN_4H_HACIM_TL = 3_000_000  # Karma Tarama icin min 4 saatlik hacim (3M TL)
PB_MAKS_EMA21_UZAK_YUZDE = 3.0
SQZ_MIN_HACIM_ORANI = 1.30
RS_DIRENC_PERIYOT = 20
RS_MIN_HACIM_ORANI = 1.50
RS_MIN_XU100_FARK = 2.0
DIV_MIN_RSI_ARTIS = 3.0

# --- ÖZEL PANEL: MALİBABA (1G EMA34 TAZE KALKIŞ & ÇİZGİDE) ---
MALIBABA_EMA34_MIN_PCT = -0.50
MALIBABA_EMA34_MAX_PCT = 3.50
MALIBABA_RSI_ALT = 50.0
MALIBABA_RSI_UST = 62.0
MALIBABA_MUM_GUCU_MIN = 0.65
MALIBABA_MAX_GUN = 3
MALIBABA_MAX_GUNLUK_PCT = 5.0

HACIM_ORT_PERIYOT = 20
ANA_HACIM_FILTRESI_AKTIF = False
ANA_HACIM_CARPANI = 1.20
MIN_4H_ISLEM_HACMI_TL = 0

# --- CANLI İLK TESPİT HAFIZASI (GITHUB PAGES STATE.JSON) ---
STATE_URL = "https://shervum.github.io/bist-tarama/state.json"

# --- GOOGLE E-TABLOLAR (GITHUB SECRETS ILE OTOMATIK AKTARIM) ---
GSHEET_TABLO_ADI = "BIST_4H_TEK_TABLO"
GSHEET_WEB_URL = "https://docs.google.com/spreadsheets/d/1bA5bgC6Uu20B4vi18-QeHgF1ZurM1rPmBjn3s6SGP5A/edit"
AYNI_GUN_TEKRAR_EKLEME = True  # Ayni gun icinde tekrar eklemez, farkli gunde yeni satir acar

# --- BIST RESMİ TATİL & YARIM GÜN TAKVİMİ (2026-2027) ---
BIST_TATILLER = {
    # 2026
    "2026-01-01",  # Yilbasi
    "2026-03-20", "2026-03-21", "2026-03-22",  # Ramazan Bayrami
    "2026-04-23",  # 23 Nisan
    "2026-05-01",  # 1 Mayis
    "2026-05-19",  # 19 Mayis
    "2026-05-27", "2026-05-28", "2026-05-29", "2026-05-30",  # Kurban Bayrami
    "2026-07-15",  # 15 Temmuz
    "2026-08-30",  # 30 Agustos
    "2026-10-29",  # 29 Ekim
    # 2027
    "2027-01-01",  # Yilbasi
    "2027-03-09", "2027-03-10", "2027-03-11",  # Ramazan Bayrami
    "2027-04-23",  # 23 Nisan
    "2027-05-01",  # 1 Mayis
    "2027-05-16", "2027-05-17", "2027-05-18", "2027-05-19",  # Kurban Bayrami + 19 Mayis
    "2027-07-15",  # 15 Temmuz
    "2027-08-30",  # 30 Agustos
    "2027-10-29",  # 29 Ekim
}
BIST_YARIM_GUNLER = {
    "2026-03-19", "2026-05-26", "2026-10-28",
    "2027-03-08", "2027-05-15", "2027-10-28",
}


def _bist_tatil_mi(tarih) -> bool:
    return (tarih.weekday() >= 5) or (tarih.strftime("%Y-%m-%d") in BIST_TATILLER)


def _bist_yarim_gun_mu(tarih) -> bool:
    return (tarih.weekday() < 5) and (tarih.strftime("%Y-%m-%d") in BIST_YARIM_GUNLER)


def _son_islem_gunu(simdi_ist: datetime):
    """Hafta sonu ve BIST resmi tatillerini atlayarak en son BIST islem gununu dondurur."""
    d = simdi_ist.date()
    if (not _bist_tatil_mi(d)) and simdi_ist.hour < 10:
        d = d - timedelta(days=1)
    for _ in range(14):
        if not _bist_tatil_mi(d):
            return d
        d = d - timedelta(days=1)
    return simdi_ist.date()


def _http_istek_retry(method: str, url: str, retries: int = 3, timeout: int = 20, **kwargs):
    """Ustel bekleme (backoff) ile guvenli HTTP istegi."""
    son_hata = None
    for deneme in range(retries):
        try:
            r = requests.request(method, url, timeout=timeout, **kwargs)
            r.raise_for_status()
            return r
        except Exception as e:
            son_hata = e
            if deneme < retries - 1:
                time.sleep(1.0 * (2 ** deneme))
    raise son_hata


# =====================================================================
# 2) BIST TÜM HİSSELER VE PAKETLİ VERİ İNDİRME
# =====================================================================

SEKTOR_CEVIRI = {
    "Finance": "Finans",
    "Energy Minerals": "Enerji",
    "Utilities": "Enerji/Altyapı",
    "Electronic Technology": "Teknoloji/Savunma",
    "Technology Services": "Yazılım/BT",
    "Producer Manufacturing": "Sanayi/Üretim",
    "Non-Energy Minerals": "Maden/Çimento",
    "Process Industries": "Kimya/Malzeme",
    "Industrial Services": "İnşaat/Taahhüt",
    "Transportation": "Ulaştırma",
    "Retail Trade": "Perakende",
    "Consumer Non-Durables": "Gıda/Tüketim",
    "Consumer Durables": "Dayanıklı Tüketim",
    "Consumer Services": "Turizm/Hizmet",
    "Health Technology": "Sağlık",
    "Health Services": "Sağlık Hizmet",
    "Communications": "İletişim",
    "Commercial Services": "Ticari Hizmet",
    "Distribution Services": "Dağıtım",
    "Miscellaneous": "Holding/Diğer",
}


def tv_bist_tarama_cek(retries: int = 3) -> tuple:
    """
    TradingView Turkey Scanner'dan tum BIST hisseleri icin sembol, sektor ve tam OHLCV + gunluk % ceker.
    Donus: (stocks, sektor_map, tv_fiyat_map)
    """
    headers = {"User-Agent": "Mozilla/5.0"}
    url = "https://scanner.tradingview.com/turkey/scan"
    payload = {
        "filter": [
            {"left": "exchange", "operation": "equal", "right": "BIST"},
            {"left": "type", "operation": "equal", "right": "stock"},
        ],
        "options": {"lang": "tr"},
        "markets": ["turkey"],
        "symbols": {"query": {"types": []}, "tickers": []},
        "columns": ["name", "sector", "open", "high", "low", "close", "change", "volume"],
        "sort": {"sortBy": "name", "sortOrder": "asc"},
        "range": [0, 1500],
    }
    r = _http_istek_retry("POST", url, retries=retries, timeout=20, json=payload, headers=headers)
    data = r.json().get("data", [])
    cekilme_saat = datetime.now(ZoneInfo("Europe/Istanbul")).strftime("%H:%M")
    sektor_map = {}
    tv_fiyat_map = {}
    stock_set = set()
    for item in data:
        s_raw = item.get("s", "")
        if ":" not in s_raw:
            continue
        sym = s_raw.split(":")[1].strip().upper()
        if sym.isalnum() and 3 <= len(sym) <= 6 and sym not in HARIC_SEMBOLLER:
            stock_set.add(sym)
            d_cols = item.get("d", [])
            if len(d_cols) >= 2 and isinstance(d_cols[1], str) and d_cols[1].strip():
                ham_sek = d_cols[1].strip()
                sektor_map[sym] = SEKTOR_CEVIRI.get(ham_sek, ham_sek)
            # d_cols: [0:name, 1:sector, 2:open, 3:high, 4:low, 5:close, 6:change, 7:volume]
            if len(d_cols) >= 6 and isinstance(d_cols[5], (int, float)) and np.isfinite(d_cols[5]) and d_cols[5] > 0:
                op_v = float(d_cols[2]) if (isinstance(d_cols[2], (int, float)) and np.isfinite(d_cols[2]) and d_cols[2] > 0) else None
                hi_v = float(d_cols[3]) if (isinstance(d_cols[3], (int, float)) and np.isfinite(d_cols[3]) and d_cols[3] > 0) else None
                lo_v = float(d_cols[4]) if (isinstance(d_cols[4], (int, float)) and np.isfinite(d_cols[4]) and d_cols[4] > 0) else None
                cl_v = float(d_cols[5])
                chg_v = round(float(d_cols[6]), 2) if (len(d_cols) >= 7 and isinstance(d_cols[6], (int, float)) and np.isfinite(d_cols[6])) else None
                vol_v = float(d_cols[7]) if (len(d_cols) >= 8 and isinstance(d_cols[7], (int, float)) and np.isfinite(d_cols[7]) and d_cols[7] >= 0) else None
                tv_fiyat_map[sym] = {
                    "fiyat": round(cl_v, 2),
                    "open": op_v,
                    "high": hi_v,
                    "low": lo_v,
                    "volume": vol_v,
                    "gunluk_pct": chg_v,
                    "kaynak": "TV",
                    "saat": cekilme_saat,
                }
    return sorted(stock_set), sektor_map, tv_fiyat_map


def get_all_bist_stocks():
    headers = {"User-Agent": "Mozilla/5.0"}

    # 1. Kaynak: TradingView Turkey Scanner (retry destekli)
    try:
        stocks, sektor_map, tv_fiyat_map = tv_bist_tarama_cek(retries=3)
        if len(stocks) >= 150:
            kaynak_kod = "TV" if len(stocks) >= 400 else "TV_EKSIK"
            return stocks, kaynak_kod, sektor_map, tv_fiyat_map
    except Exception as e:
        print(f"TradingView API hatasi (3 deneme): {e}")

    # 2. Kaynak (Yedek): Bigpara API
    try:
        r = _http_istek_retry("GET", "https://bigpara.hurriyet.com.tr/api/v1/hisse/list", retries=2, timeout=20, headers=headers)
        data = r.json().get("data", [])
        stocks = sorted({
            str(item.get("kod", "")).strip().upper()
            for item in data
            if item.get("kod") and str(item.get("tip", "H")).upper() == "H"
        })
        stocks = [k for k in stocks if k.isalnum() and 3 <= len(k) <= 6 and k not in HARIC_SEMBOLLER]
        if len(stocks) >= 150:
            return stocks, "BIGPARA", {}, {}
    except Exception as e:
        print(f"Bigpara API hatasi: {e}")

    yedek = [
        "AEFES", "AKBNK", "AKSEN", "ALARK", "ARCLK", "ASELS", "ASTOR", "BIMAS", "BRSAN", "CCOLA",
        "CIMSA", "DOAS", "DOHOL", "ECILC", "EGEEN", "EKGYO", "ENJSA", "ENKAI", "EREGL", "FROTO",
        "GARAN", "GESAN", "GUBRF", "HALKB", "HEKTS", "ISCTR", "KCHOL", "KONTR", "KRDMD", "MGROS",
        "MIATK", "ODAS", "OTKAR", "OYAKC", "PETKM", "PGSUS", "SAHOL", "SASA", "SISE", "SMRTG",
        "SOKM", "TAVHL", "TCELL", "THYAO", "TKFEN", "TOASO", "TSKB", "TTKOM", "TUPRS", "ULKER",
        "VAKBN", "VESTL", "YEOTK", "YKBNK", "ZOREN",
    ]
    return [k for k in yedek if k not in HARIC_SEMBOLLER], "SABIT_55", {}, {}


def download_in_batches(tickers, period, interval, batch_size=BATCH_SIZE):
    frames = {}
    toplam = len(tickers)
    basarisiz_paket = 0
    for i in range(0, toplam, batch_size):
        batch = tickers[i : i + batch_size]
        df = pd.DataFrame()
        for deneme in range(2):
            with contextlib.redirect_stderr(io.StringIO()), contextlib.redirect_stdout(io.StringIO()):
                try:
                    df = yf.download(
                        batch,
                        period=period,
                        interval=interval,
                        group_by="ticker",
                        auto_adjust=USE_DIV_ADJ,
                        progress=False,
                        threads=True,
                    )
                except Exception:
                    df = pd.DataFrame()
            if df is not None and not df.empty:
                break
            if deneme == 0:
                time.sleep(1.5)

        if df is None or df.empty:
            basarisiz_paket += 1
            continue

        if not isinstance(df.columns, pd.MultiIndex):
            if len(batch) == 1 and all(c in df.columns for c in ["Open", "High", "Low", "Close"]):
                df_t = df.dropna(subset=["Open", "High", "Low", "Close"])
                if not df_t.empty:
                    frames[batch[0]] = df_t
        else:
            lvl0 = set(df.columns.get_level_values(0))
            for tkr in batch:
                if tkr in lvl0:
                    sub = df[tkr]
                    if all(c in sub.columns for c in ["Open", "High", "Low", "Close"]):
                        df_t = sub.dropna(subset=["Open", "High", "Low", "Close"])
                        if not df_t.empty:
                            frames[tkr] = df_t

        if i + batch_size < toplam:
            time.sleep(BATCH_SLEEP_SN)
    if basarisiz_paket > 0:
        print(f"   [UYARI] {interval} indirmesinde {basarisiz_paket} paket bos/hatali dondu ({len(frames)}/{toplam} hisse alindi).")
    return frames


# =====================================================================
# 3) VERİ HAZIRLAMA YARDIMCILARI
# =====================================================================

def saatlik_temizle(df_1h):
    if df_1h is None or df_1h.empty:
        return None
    cols = ["Open", "High", "Low", "Close"]
    if not all(c in df_1h.columns for c in cols):
        return None

    out = df_1h[cols].dropna().copy()
    if out.empty:
        return None
    if "Volume" in df_1h.columns:
        out["Volume"] = df_1h.loc[out.index, "Volume"].fillna(0.0)
    else:
        out["Volume"] = 0.0

    if out.index.tz is None:
        out.index = out.index.tz_localize("UTC")
    out.index = out.index.tz_convert("Europe/Istanbul").tz_localize(None)
    out = out[~out.index.duplicated(keep="last")].sort_index()
    try:
        out = out.between_time("10:00", "18:15")
    except Exception:
        pass
    return out if not out.empty else None


def saatlikten_4s_yap(df_1h_clean):
    if df_1h_clean is None or df_1h_clean.empty:
        return None
    df_tmp = df_1h_clean.copy()
    df_tmp.index = df_tmp.index.map(
        lambda ts: ts.replace(hour=17, minute=59) if ts.hour == 18 else ts
    )
    df_4h = df_tmp.resample("4h", origin="start_day", offset="2h").agg({
        "Open": "first",
        "High": "max",
        "Low": "min",
        "Close": "last",
        "Volume": "sum",
    }).dropna(subset=["Open", "High", "Low", "Close"])
    return df_4h if not df_4h.empty else None


def eksik_gunu_tamamla(
    df_d,
    df_h_clean,
    tv_ohlcv=None,
    hedef_tarih=None,
    tv_yeni_bar_izin=False,
    tv_guncelle_izin=True,
    seans_acik=False,
):
    """
    Gunluk seriyi saatlik veri ve tarih dogrulamali TradingView OHLCV ile tamamlar.
    Gecmis gunlerin barlarini ASLA ezmez; sadece hedef_tarih ile eslesen son bari gunceller.
    Donus: (df_1d, yeni_gun_eklendi_mi)
    """
    if df_d is None or df_d.empty:
        return None, False
    cols = ["Open", "High", "Low", "Close"]
    out = df_d[cols].dropna().copy()
    if out.empty:
        return None, False
    if "Volume" in df_d.columns:
        out["Volume"] = df_d.loc[out.index, "Volume"].fillna(0.0)
    else:
        out["Volume"] = 0.0
    if out.index.tz is None:
        out.index = out.index.tz_localize("UTC")
    out.index = out.index.tz_convert("Europe/Istanbul").tz_localize(None)
    out.index = out.index.normalize()
    out = out[~out.index.duplicated(keep="last")].sort_index()

    yeni_gun_eklendi = False
    if df_h_clean is not None and not df_h_clean.empty:
        agg_dict = {"Open": "first", "High": "max", "Low": "min", "Close": "last"}
        if "Volume" in df_h_clean.columns:
            agg_dict["Volume"] = "sum"
        gunluk_h = df_h_clean[list(agg_dict.keys())].resample("1D").agg(agg_dict).dropna(subset=cols)
        if "Volume" not in gunluk_h.columns:
            gunluk_h["Volume"] = 0.0

        eksik_gunler = gunluk_h[gunluk_h.index > out.index[-1]]
        son_gun = out.index[-1]
        if son_gun in gunluk_h.index:
            gh_son = gunluk_h.loc[son_gun]
            if np.isfinite(gh_son["High"]) and gh_son["High"] > out.at[son_gun, "High"]:
                out.at[son_gun, "High"] = float(gh_son["High"])
            if np.isfinite(gh_son["Low"]) and gh_son["Low"] < out.at[son_gun, "Low"]:
                out.at[son_gun, "Low"] = float(gh_son["Low"])
            # Kapanmis/gecmis gunun resmi 1d kapanisini karanlik odasiz 1h kapanisi ile ezme
            if seans_acik and (hedef_tarih is None or son_gun.date() == hedef_tarih):
                if np.isfinite(gh_son["Close"]) and gh_son["Close"] > 0:
                    out.at[son_gun, "Close"] = float(gh_son["Close"])
            if "Volume" in gh_son.index and np.isfinite(gh_son["Volume"]) and gh_son["Volume"] > out.at[son_gun, "Volume"]:
                out.at[son_gun, "Volume"] = float(gh_son["Volume"])

        if not eksik_gunler.empty:
            out = pd.concat([out, eksik_gunler])
            out = out[~out.index.duplicated(keep="last")].sort_index()
            yeni_gun_eklendi = True

    # Tarih dogrulamali TradingView OHLCV hizalama (gecmis gun barlari asla ezilmez)
    if isinstance(tv_ohlcv, dict) and hedef_tarih is not None and not out.empty:
        tv_c = tv_ohlcv.get("fiyat")
        if tv_c is not None and np.isfinite(tv_c) and tv_c > 0:
            tv_c = float(tv_c)
            tv_o = tv_ohlcv.get("open")
            tv_h = tv_ohlcv.get("high")
            tv_l = tv_ohlcv.get("low")
            tv_v = tv_ohlcv.get("volume")
            son_idx = out.index[-1]

            if son_idx.date() == hedef_tarih and tv_guncelle_izin:
                if tv_o and np.isfinite(tv_o) and tv_o > 0:
                    out.at[son_idx, "Open"] = float(tv_o)
                out.at[son_idx, "Close"] = tv_c
                hi_aday = [float(out.at[son_idx, "High"]), tv_c]
                if tv_o and np.isfinite(tv_o) and tv_o > 0:
                    hi_aday.append(float(tv_o))
                if tv_h and np.isfinite(tv_h) and tv_h > 0:
                    hi_aday.append(float(tv_h))
                out.at[son_idx, "High"] = max(hi_aday)
                lo_aday = [float(out.at[son_idx, "Low"]), tv_c]
                if tv_o and np.isfinite(tv_o) and tv_o > 0:
                    lo_aday.append(float(tv_o))
                if tv_l and np.isfinite(tv_l) and tv_l > 0:
                    lo_aday.append(float(tv_l))
                out.at[son_idx, "Low"] = min(lo_aday)
                if tv_v is not None and np.isfinite(tv_v) and tv_v > out.at[son_idx, "Volume"]:
                    out.at[son_idx, "Volume"] = float(tv_v)
            elif (
                son_idx.date() < hedef_tarih
                and tv_yeni_bar_izin
                and tv_o and np.isfinite(tv_o) and tv_o > 0
                and tv_h and np.isfinite(tv_h) and tv_h > 0
                and tv_l and np.isfinite(tv_l) and tv_l > 0
                and (tv_v is None or tv_v > 0)
            ):
                yeni_ts = pd.Timestamp(hedef_tarih)
                yeni_satir = pd.DataFrame(
                    [{
                        "Open": float(tv_o),
                        "High": max(float(tv_h), float(tv_o), tv_c),
                        "Low": min(float(tv_l), float(tv_o), tv_c),
                        "Close": tv_c,
                        "Volume": float(tv_v) if (tv_v is not None and np.isfinite(tv_v)) else 0.0,
                    }],
                    index=[yeni_ts],
                )
                out = pd.concat([out, yeni_satir])
                out = out[~out.index.duplicated(keep="last")].sort_index()
                yeni_gun_eklendi = True

    return out, yeni_gun_eklendi


def _state_zamani_coz(val) -> datetime:
    try:
        return datetime.strptime(str(val).strip(), "%d.%m.%Y %H:%M")
    except Exception:
        return datetime.min


def _state_ayristir(data: dict) -> tuple:
    """Eski state.json dosyalarindan active icindeki TG_* anahtarlarini tg_state'e ayirir."""
    raw_active = data.get("active", {}) if isinstance(data.get("active"), dict) else {}
    raw_tg = data.get("tg_state", {}) if isinstance(data.get("tg_state"), dict) else {}

    temiz_active = {}
    temiz_tg = dict(raw_tg)
    for k, v in raw_active.items():
        if str(k).startswith("TG_"):
            temiz_tg.setdefault(k, v)
        else:
            temiz_active[k] = v
    return temiz_active, temiz_tg


def onceki_durum_yukle() -> tuple:
    """Yerel cache ve canli GitHub Pages state.json kaynaklarindan (active, tg_state) yukler."""
    adaylar = []

    if os.path.exists("state.json"):
        try:
            with open("state.json", "r", encoding="utf-8") as f:
                data = json.load(f)
            if isinstance(data, dict) and isinstance(data.get("active"), dict):
                act, tg_s = _state_ayristir(data)
                ts = _state_zamani_coz(data.get("updated_at"))
                if ts > datetime.min or act or tg_s:
                    adaylar.append((ts, "cache", act, tg_s))
        except Exception:
            pass

    for _ in range(2):
        try:
            r = requests.get(
                f"{STATE_URL}?t={int(time.time())}",
                headers={"User-Agent": "Mozilla/5.0", "Cache-Control": "no-cache"},
                timeout=15,
            )
            if r.status_code == 200:
                data = r.json()
                if isinstance(data, dict) and isinstance(data.get("active"), dict):
                    act, tg_s = _state_ayristir(data)
                    ts = _state_zamani_coz(data.get("updated_at"))
                    if ts > datetime.min or act or tg_s:
                        adaylar.append((ts, "pages", act, tg_s))
                break
        except Exception:
            time.sleep(1.0)

    if not adaylar:
        return {}, {}
    adaylar.sort(key=lambda x: x[0], reverse=True)
    return adaylar[0][2], adaylar[0][3]


def durum_dosyasi_kaydet(
    aktif_durum: dict,
    tr_time: str,
    yol: str = "_site/state.json",
    tg_state: dict = None,
):
    """Aktif tarama sinyallerini ve Telegram bildirim durumunu kaydeder."""
    os.makedirs(os.path.dirname(yol) or ".", exist_ok=True)
    temiz_active = {k: v for k, v in (aktif_durum or {}).items() if not str(k).startswith("TG_")}
    tgs = tg_state if isinstance(tg_state, dict) else {}
    payload = {
        "updated_at": tr_time,
        "count": len(temiz_active),
        "active": temiz_active,
        "tg_state": tgs,
    }
    with open(yol, "w", encoding="utf-8") as f:
        json.dump(payload, f, ensure_ascii=False, indent=2)


def _ilk_tespit_coz(prev_state: dict, new_state: dict, anahtar: str, tr_time: str, guncel_fiyat: float) -> tuple:
    """
    Hisse bir onceki taramada ayni anahtarla aktifse ilk tespit saatini ve fiyatini korur.
    Taramadan dustuyse (onceki state'te yoksa) yeni tarama saati ve fiyatini kaydeder.
    """
    eski = prev_state.get(anahtar)
    if (
        isinstance(eski, dict)
        and isinstance(eski.get("saat"), str)
        and eski.get("saat")
        and isinstance(eski.get("fiyat"), (int, float))
        and np.isfinite(eski["fiyat"])
        and eski["fiyat"] > 0
    ):
        saat = eski["saat"]
        fiyat = round(float(eski["fiyat"]), 2)
    else:
        saat = tr_time
        fiyat = round(float(guncel_fiyat), 2)
    new_state[anahtar] = {"saat": saat, "fiyat": fiyat}
    return saat, fiyat


def hesapla_destek_direnc(df_d: pd.DataFrame, fiyat: float, atr_d: float = np.nan, extra_levels: list = None) -> dict:
    """
    Kurumsal Destek & Direnc Motoru (v3.0):
    - Son 260 islem gunu (~1 yil) uzerinde gercek yapisal swingler (L=5/R=5 & L=8/R=8) + son 15 bara cevik yakin swing (L=3/R=2)
    - Tekil pencere zirve/dip raflari (252G/52H, 120G, 55G — ayni dip 3 kez agirliklanmaz)
    - ATR tavanli (volatility-capped) guclu-merkezli bolge kumeleme + yon korumali 52H etiketleme
    - Testere (chop-through) filtreli gercek donus (rejection) temas sayimi + dinamik seviye temas korumasi
    """
    bos = {"d1": None, "d2": None, "r1": None, "r2": None}
    if df_d is None or df_d.empty or not np.isfinite(fiyat) or fiyat <= 0:
        return bos

    sub = df_d.iloc[-260:].copy()
    opens = sub["Open"].values.astype(float)
    highs = sub["High"].values.astype(float)
    lows = sub["Low"].values.astype(float)
    closes = sub["Close"].values.astype(float)
    body_hi = np.maximum(opens, closes)
    body_lo = np.minimum(opens, closes)
    n = len(sub)
    atr_eff = float(atr_d) if (np.isfinite(atr_d) and atr_d > 0) else (fiyat * 0.025)
    wick_esik = min(fiyat * 0.025, max(fiyat * 0.010, atr_eff * 0.35))

    ham = []  # (fiyat, etiket, agirlik, bar_idx, tur)  tur: 'H'/'L'/'X'/'D'
    eklenen_hi_idx = set()
    eklenen_lo_idx = set()

    # 1) Yapisal swingler: L=5/R=5 (orta) ve L=8/R=8 (makro) — fitil + belirgin govde kapanis taban/tavani
    if n >= 13:
        for i in range(5, n - 5):
            hi_w = highs[i - 5 : i + 6]
            lo_w = lows[i - 5 : i + 6]
            yakin_bonus = 0.6 if i >= n - 90 else 0.0
            if np.isfinite(highs[i]) and np.isfinite(np.nanmax(hi_w)) and highs[i] >= np.nanmax(hi_w):
                if i == 5 or highs[i] > highs[i - 1]:
                    is_maj = (i >= 8 and i < n - 8 and highs[i] >= np.nanmax(highs[i - 8 : i + 9]))
                    ham.append((float(highs[i]), "Yatay", (5.0 if is_maj else 3.0) + yakin_bonus, i, "H"))
                    eklenen_hi_idx.add(i)
                    if np.isfinite(body_hi[i]) and body_hi[i] > 0 and (highs[i] - body_hi[i]) >= wick_esik:
                        ham.append((float(body_hi[i]), "Gövde", (3.2 if is_maj else 2.4) + yakin_bonus, i, "H"))
            if np.isfinite(lows[i]) and np.isfinite(np.nanmin(lo_w)) and lows[i] <= np.nanmin(lo_w):
                if i == 5 or lows[i] < lows[i - 1]:
                    is_maj = (i >= 8 and i < n - 8 and lows[i] <= np.nanmin(lows[i - 8 : i + 9]))
                    ham.append((float(lows[i]), "Yatay", (5.0 if is_maj else 3.0) + yakin_bonus, i, "L"))
                    eklenen_lo_idx.add(i)
                    if np.isfinite(body_lo[i]) and body_lo[i] > 0 and (body_lo[i] - lows[i]) >= wick_esik:
                        ham.append((float(body_lo[i]), "Gövde", (3.2 if is_maj else 2.4) + yakin_bonus, i, "L"))

    # 1b) Cevik yakin swing katmani (son 15 bar, L=3/R=2): son 1-2 haftadaki gercek donusleri kacirmaz
    if n >= 8:
        for i in range(max(3, n - 15), n - 2):
            hi_w = highs[i - 3 : i + 3]
            lo_w = lows[i - 3 : i + 3]
            if i not in eklenen_hi_idx and np.isfinite(highs[i]) and np.isfinite(np.nanmax(hi_w)) and highs[i] >= np.nanmax(hi_w):
                if highs[i] > highs[i - 1]:
                    ham.append((float(highs[i]), "Yatay", 2.8, i, "H"))
                    if np.isfinite(body_hi[i]) and body_hi[i] > 0 and (highs[i] - body_hi[i]) >= wick_esik:
                        ham.append((float(body_hi[i]), "Gövde", 2.2, i, "H"))
            if i not in eklenen_lo_idx and np.isfinite(lows[i]) and np.isfinite(np.nanmin(lo_w)) and lows[i] <= np.nanmin(lo_w):
                if lows[i] < lows[i - 1]:
                    ham.append((float(lows[i]), "Yatay", 2.8, i, "L"))
                    if np.isfinite(body_lo[i]) and body_lo[i] > 0 and (body_lo[i] - lows[i]) >= wick_esik:
                        ham.append((float(body_lo[i]), "Gövde", 2.2, i, "L"))

    # 2) Tekil pencere zirve / dip raflari (en genisten baslar, ayni seviye 3 kez ust uste yazilmaz)
    tol_dedup = min(fiyat * 0.015, max(fiyat * 0.008, atr_eff * 0.25))
    eklenen_p_hi = []
    eklenen_p_lo = []
    raw_52h_hi = np.nan
    raw_52h_lo = np.nan
    for pencere, lbl_hi, lbl_lo, w_p in (
        (252, "52H Zirve" if n >= 200 else "Dönem Zirve", "52H Dip" if n >= 200 else "Dönem Dip", 4.5),
        (120, "Yatay", "Yatay", 3.3),
        (55, "Yatay", "Yatay", 2.6),
    ):
        if n >= min(pencere, 30):
            dilim = sub.iloc[-pencere:] if n >= pencere else sub
            hi_m = float(np.nanmax(dilim["High"].values.astype(float)))
            lo_m = float(np.nanmin(dilim["Low"].values.astype(float)))
            if pencere == 252:
                raw_52h_hi, raw_52h_lo = hi_m, lo_m
            if np.isfinite(hi_m) and hi_m > 0 and all(abs(hi_m - x) > tol_dedup for x in eklenen_p_hi):
                ham.append((hi_m, lbl_hi, w_p, n - 1, "X"))
                eklenen_p_hi.append(hi_m)
            if np.isfinite(lo_m) and lo_m > 0 and all(abs(lo_m - x) > tol_dedup for x in eklenen_p_lo):
                ham.append((lo_m, lbl_lo, w_p, n - 1, "X"))
                eklenen_p_lo.append(lo_m)

    # 3) Dinamik yapisal seviyeler (EMA34/55/200, Supertrend, Major Pusula vb.)
    if extra_levels:
        for lv_f, lv_ad, lv_w in extra_levels:
            if lv_f is not None and np.isfinite(lv_f) and lv_f > 0:
                ham.append((float(lv_f), str(lv_ad), float(lv_w), -1, "D"))

    if not ham:
        return bos

    # 4) ATR tavanli guclu-merkezli (anchored) bolge kumeleme — zincirleme kaymayi onler
    tol = min(fiyat * 0.030, max(fiyat * 0.012, atr_eff * 0.45))
    ham_sirali = sorted(ham, key=lambda x: x[2], reverse=True)
    kumeler = []
    for p, lbl, w, bidx, tur in ham_sirali:
        eslesen = None
        for km in kumeler:
            if abs(p - km["anchor"]) <= tol:
                eslesen = km
                break
        if eslesen is None:
            eslesen = {
                "anchor": p,
                "sum_pw": p * w,
                "sum_w": w,
                "top_lbl": lbl,
                "top_w": w,
                "yatay_w": w if tur in ("H", "L", "X") else 0.0,
                "din_lbl": lbl if tur == "D" else "",
                "din_w": w if tur == "D" else 0.0,
                "has_res": tur == "H",
                "has_sup": tur == "L",
            }
            kumeler.append(eslesen)
        else:
            eslesen["sum_pw"] += p * w
            eslesen["sum_w"] += w
            if tur in ("H", "L", "X"):
                eslesen["yatay_w"] += w
                if lbl in ("52H Zirve", "52H Dip"):
                    eslesen["top_lbl"] = lbl
                    eslesen["top_w"] = max(eslesen["top_w"], w)
            elif w > eslesen["din_w"]:
                eslesen["din_lbl"] = lbl
                eslesen["din_w"] = w
            if tur == "H":
                eslesen["has_res"] = True
            if tur == "L":
                eslesen["has_sup"] = True

    # 5) Gercek donus (rejection) bazli temas & S/R donusum (flip) skorlamasi (testere barlari elenir)
    bolgeler = []
    zone_band = tol * 0.65
    for km in kumeler:
        merkez = km["sum_pw"] / km["sum_w"] if km["sum_w"] > 0 else km["anchor"]
        ust_b = merkez + zone_band
        alt_b = merkez - zone_band

        dokunus = 0
        son_temas = -10
        res_temas = 0
        sup_temas = 0
        # Dinamik saf kumeler icin gecmis 260 gunluk yatay temas sayilmaz (EMA34 · 10x hatasini onler)
        yatay_kume = km["yatay_w"] >= 2.0
        if yatay_kume:
            for i in range(n):
                op_i, hi_i, lo_i, cl_i = opens[i], highs[i], lows[i], closes[i]
                if not (np.isfinite(op_i) and np.isfinite(hi_i) and np.isfinite(lo_i) and np.isfinite(cl_i)):
                    continue
                # Testere / delip gecis mumu: bandin bir yanindan girip diger yanindan kapanan veya tam ortadan dograyan bar
                delip_gecti = (
                    (op_i < alt_b and cl_i > ust_b)
                    or (op_i > ust_b and cl_i < alt_b)
                    or (lo_i < alt_b and hi_i > ust_b and alt_b < cl_i < ust_b)
                )
                if delip_gecti:
                    continue
                # Direnc reddi: yukari dokunup bant ustunde kapanamama
                res_hit = (hi_i >= alt_b) and (cl_i <= ust_b) and (op_i <= ust_b)
                # Destek tepkisi: asagi dokunup bant altinda kapanamama
                sup_hit = (lo_i <= ust_b) and (cl_i >= alt_b) and (op_i >= alt_b)
                if (res_hit or sup_hit) and (i - son_temas) >= 4:
                    dokunus += 1
                    son_temas = i
                    if res_hit and (hi_i - cl_i) >= (cl_i - lo_i):
                        res_temas += 1
                    elif sup_hit:
                        sup_temas += 1

        flip_bonus = 2.0 if ((km["has_res"] and km["has_sup"]) or (res_temas >= 1 and sup_temas >= 1)) else 0.0
        toplam_skor = km["sum_w"] + min(dokunus, 8) * 1.15 + flip_bonus

        # Etiket secimi: yon korumali 52H + drift kontrolu + dinamik kumede temas sayisi yok
        top_lbl = km["top_lbl"]
        if top_lbl == "52H Dip":
            if not np.isfinite(raw_52h_lo) or raw_52h_lo <= 0 or abs(merkez - raw_52h_lo) / raw_52h_lo > 0.015:
                top_lbl = "Yatay"
            elif merkez > fiyat:
                top_lbl = "Kırılan 52H Dip"
        elif top_lbl == "52H Zirve":
            if not np.isfinite(raw_52h_hi) or raw_52h_hi <= 0 or abs(merkez - raw_52h_hi) / raw_52h_hi > 0.015:
                top_lbl = "Yatay"
            elif merkez < fiyat:
                top_lbl = "Aşılan 52H Zirve"

        if top_lbl in ("52H Zirve", "52H Dip", "Kırılan 52H Dip", "Aşılan 52H Zirve"):
            ana_lbl = f"{top_lbl} · {dokunus}x" if dokunus >= 2 else top_lbl
        elif top_lbl == "Gövde" and km["yatay_w"] >= km["din_w"]:
            ana_lbl = f"Gövde · {dokunus}x" if dokunus >= 2 else "Gövde"
        elif km["yatay_w"] >= 2.6 and (km["yatay_w"] >= km["din_w"] or dokunus >= 2):
            ana_lbl = f"Yatay · {dokunus}x" if dokunus >= 2 else "Yatay"
        elif km["din_lbl"]:
            ana_lbl = km["din_lbl"]
        else:
            ana_lbl = f"Yatay · {dokunus}x" if dokunus >= 2 else "Yatay"

        bolgeler.append((merkez, ana_lbl, toplam_skor, dokunus))

    min_gap_0 = min(fiyat * 0.022, max(fiyat * 0.008, atr_eff * 0.30))
    min_gap_12 = min(fiyat * 0.055, max(fiyat * 0.022, atr_eff * 0.75))

    def _saglam_sec(adaylar, yon_asagi: bool):
        """En yakindan baslar; cok yakin ama zayif 1-temasli bolgeler yerine hemen arkasindaki guclu bolgeyi tercih eder."""
        if not adaylar:
            return []
        sirali = sorted(adaylar, key=lambda x: x[0], reverse=yon_asagi)
        guclu = [b for b in sirali if b[3] >= 2 or b[2] >= 5.2]
        havuz = guclu if len(guclu) >= 2 else sirali
        sec = []
        for b in havuz:
            if not sec:
                sec.append((b[0], b[1]))
            elif abs(sec[-1][0] - b[0]) >= min_gap_12:
                sec.append((b[0], b[1]))
                if len(sec) == 2:
                    break
        # Guclu havuzda 2 seviye cikmadiysa tam havuzdan bosluk doldur
        if len(sec) < 2:
            for b in sirali:
                if not sec:
                    sec.append((b[0], b[1]))
                elif all(abs(s_f - b[0]) >= min_gap_12 for s_f, _ in sec):
                    sec.append((b[0], b[1]))
                    if len(sec) == 2:
                        break
        # D1 > D2 (destek) ve R1 < R2 (direnc) sirasini matematiksel olarak garanti et
        sec.sort(key=lambda x: x[0], reverse=yon_asagi)
        return sec

    d_sec = _saglam_sec([b for b in bolgeler if b[0] <= fiyat - min_gap_0], yon_asagi=True)
    r_sec = _saglam_sec([b for b in bolgeler if b[0] >= fiyat + min_gap_0], yon_asagi=False)

    # Yedek (ATH veya tarihi dip durumunda ATR/Fib seviyesi)
    while len(d_sec) < 2:
        baz = d_sec[-1][0] if d_sec else fiyat
        yeni_d = max(0.01, baz - 1.5 * atr_eff)
        d_sec.append((yeni_d, "ATR"))
    while len(r_sec) < 2:
        baz = r_sec[-1][0] if r_sec else fiyat
        yeni_r = baz + 1.618 * atr_eff
        r_sec.append((yeni_r, "ATR/Fib"))

    def paket(sev_f, sev_ad):
        return {
            "fiyat": round(float(sev_f), 2),
            "pct": round((float(sev_f) / fiyat - 1.0) * 100.0, 1),
            "kaynak": sev_ad,
        }

    return {
        "d1": paket(*d_sec[0]),
        "d2": paket(*d_sec[1]),
        "r1": paket(*r_sec[0]),
        "r2": paket(*r_sec[1]),
    }


def xu100_bilgileri_al(
    son_islem_gunu=None,
    tv_yeni_bar_izin: bool = False,
    hedef_4s_saat: int = 14,
    tv_4s_izin: bool = True,
    seans_acik: bool = False,
    hafta_ici_gecici: bool = False,
):
    """XU100 icin 20 bar 4H getiri, guncel fiyat, gunluk % ve Rontgen seviyesinde piyasa rejimi analizi dondurur."""
    info = {
        "getiri_20b": 0.0,
        "getiri_20g_1d": 0.0,
        "fiyat": None,
        "gunluk_yuzde": None,
        "skor": 50,
        "rejim": "🟡 BEKLEMEDE",
        "rejim_kod": "BEKLEMEDE",
        "w_t3": "—",
        "d_e34": "—",
        "d_e200": "—",
        "st": "—",
        "macd": "—",
        "rsi": None,
        "adx": "—",
        "atr_pct": None,
        "sr": {"d1": None, "d2": None, "r1": None, "r2": None},
        "yorum": "Endeks verisi hesaplanamadı.",
        "tavsiye": "Standart risk yönetimi uygulayın.",
        "oz": "Endeks verisi hesaplanamadı; standart risk yönetimi uygulayın.",
        "og": [],
        "orisk": [],
        "sc": [0, 0, 0],
        "rg": None,
    }
    tv_xu_ohlcv = None
    tv_xu_close = None
    tv_xu_chg = None
    try:
        r_xu = _http_istek_retry(
            "POST",
            "https://scanner.tradingview.com/turkey/scan",
            retries=3,
            timeout=12,
            json={"symbols": {"tickers": ["BIST:XU100"]}, "columns": ["name", "open", "high", "low", "close", "change", "volume"]},
            headers={"User-Agent": "Mozilla/5.0"},
        )
        d_xu = r_xu.json().get("data", [])
        if d_xu and len(d_xu[0].get("d", [])) >= 6:
            row_x = d_xu[0]["d"]
            c_v = row_x[4]
            ch_v = row_x[5]
            if isinstance(c_v, (int, float)) and np.isfinite(c_v) and c_v > 0:
                tv_xu_close = float(c_v)
                tv_xu_ohlcv = {
                    "fiyat": tv_xu_close,
                    "open": float(row_x[1]) if (isinstance(row_x[1], (int, float)) and np.isfinite(row_x[1]) and row_x[1] > 0) else None,
                    "high": float(row_x[2]) if (isinstance(row_x[2], (int, float)) and np.isfinite(row_x[2]) and row_x[2] > 0) else None,
                    "low": float(row_x[3]) if (isinstance(row_x[3], (int, float)) and np.isfinite(row_x[3]) and row_x[3] > 0) else None,
                    "volume": float(row_x[6]) if (len(row_x) >= 7 and isinstance(row_x[6], (int, float)) and np.isfinite(row_x[6]) and row_x[6] >= 0) else None,
                }
            if isinstance(ch_v, (int, float)) and np.isfinite(ch_v):
                tv_xu_chg = float(ch_v)
    except Exception as e:
        print(f"   [UYARI] XU100 TradingView verisi alinamadi: {e}")

    try:
        with contextlib.redirect_stderr(io.StringIO()), contextlib.redirect_stdout(io.StringIO()):
            df_h = yf.download("XU100.IS", period="180d", interval="1h", auto_adjust=USE_DIV_ADJ, progress=False)
        if df_h is not None and not df_h.empty and isinstance(df_h.columns, pd.MultiIndex):
            df_h.columns = df_h.columns.get_level_values(0)
        c1 = saatlik_temizle(df_h)
        df_4h = saatlikten_4s_yap(c1)
        # XU100 4S son barina da hisselerle hizali sekilde canli TV kapanisi yansitilir (RS sapmasini onler)
        if (
            df_4h is not None
            and not df_4h.empty
            and tv_xu_close is not None
            and tv_xu_close > 0
            and tv_4s_izin
            and son_islem_gunu is not None
        ):
            son_xu_4h = df_4h.index[-1]
            if son_xu_4h.date() == son_islem_gunu and son_xu_4h.hour == hedef_4s_saat:
                df_4h.at[son_xu_4h, "Close"] = tv_xu_close
                if tv_xu_close > df_4h.at[son_xu_4h, "High"]:
                    df_4h.at[son_xu_4h, "High"] = tv_xu_close
                if tv_xu_close < df_4h.at[son_xu_4h, "Low"]:
                    df_4h.at[son_xu_4h, "Low"] = tv_xu_close
        if df_4h is not None and len(df_4h) > RS_DIRENC_PERIYOT + 1:
            c_now = float(df_4h["Close"].iloc[-1])
            c_old = float(df_4h["Close"].iloc[-(RS_DIRENC_PERIYOT + 1)])
            if c_old > 0:
                info["getiri_20b"] = (c_now / c_old - 1.0) * 100.0

        with contextlib.redirect_stderr(io.StringIO()), contextlib.redirect_stdout(io.StringIO()):
            df_d_raw = yf.download("XU100.IS", period="2y", interval="1d", auto_adjust=USE_DIV_ADJ, progress=False)
        if df_d_raw is not None and not df_d_raw.empty and isinstance(df_d_raw.columns, pd.MultiIndex):
            df_d_raw.columns = df_d_raw.columns.get_level_values(0)
        df_d, _ = eksik_gunu_tamamla(
            df_d_raw,
            c1,
            tv_ohlcv=tv_xu_ohlcv,
            hedef_tarih=son_islem_gunu,
            tv_yeni_bar_izin=tv_yeni_bar_izin,
            tv_guncelle_izin=tv_4s_izin,
            seans_acik=seans_acik,
        )

        if df_d is not None and len(df_d) >= 22:
            c_d_now = float(df_d["Close"].iloc[-1])
            c_d_20 = float(df_d["Close"].iloc[-21])
            if np.isfinite(c_d_now) and np.isfinite(c_d_20) and c_d_20 > 0:
                info["getiri_20g_1d"] = (c_d_now / c_d_20 - 1.0) * 100.0

        # Fiyat ve gunluk % ayri dallarda cozulur (tv_xu_close var ama tv_xu_chg yoksa % bos kalmaz)
        son_tarih = son_islem_gunu
        if tv_xu_close is not None:
            info["fiyat"] = tv_xu_close
        elif c1 is not None and not c1.empty:
            info["fiyat"] = float(c1["Close"].iloc[-1])
            son_tarih = c1.index[-1].date()
        elif df_d is not None and not df_d.empty:
            info["fiyat"] = float(df_d["Close"].iloc[-1])
            son_tarih = df_d.index[-1].date()

        if tv_xu_chg is not None:
            info["gunluk_yuzde"] = tv_xu_chg
        elif info["fiyat"] is not None and df_d is not None and len(df_d) >= 2:
            ref_tarih = son_tarih if son_tarih is not None else df_d.index[-1].date()
            onceki = df_d[df_d.index.date < ref_tarih]
            if not onceki.empty:
                prev_c = float(onceki["Close"].iloc[-1])
                if prev_c > 0:
                    info["gunluk_yuzde"] = (info["fiyat"] / prev_c - 1.0) * 100.0

        # --- BIST100 PİYASA REJİMİ ANALİZİ (EVRENSEL v3 PARAMETRELERİYLE) ---
        if df_d is not None and len(df_d) >= 60:
            d = df_d.copy()
            d["EMA34"] = hesapla_ema(d["Close"], 34)
            d["EMA200"] = hesapla_ema(d["Close"], 200)
            d["T3"] = hesapla_tillson_t3(d, 5, 0.7)
            d["RSI14"] = hesapla_rsi_wilder(d["Close"], 14)
            d_st_val, d_st_dir = hesapla_supertrend(d, period=10, multiplier=3.0)
            d_macd, d_sig, d_hist = hesapla_macd(d["Close"])
            d_atr = hesapla_atr_wilder(d, 14)
            d_adx, d_pdi, d_mdi = hesapla_adx_wilder(d, 14)

            cd = float(d["Close"].iloc[-1])
            e34 = float(d["EMA34"].iloc[-1])
            e200 = float(d["EMA200"].iloc[-1]) if len(d) >= 150 else np.nan
            t3_d = float(d["T3"].iloc[-1])
            pt3_d = float(d["T3"].iloc[-2])
            st_al = int(d_st_dir.iloc[-1]) == 1
            rsi_d = float(d["RSI14"].iloc[-1])
            atr_d = float(d_atr.iloc[-1])
            adx_now = float(d_adx.iloc[-1])
            adx_prev3 = float(d_adx.iloc[-4]) if len(d) >= 20 else adx_now
            pdi_d = float(d_pdi.iloc[-1])
            mdi_d = float(d_mdi.iloc[-1])
            macd_al = float(d_macd.iloc[-1]) > float(d_sig.iloc[-1])
            hist_art = float(d_hist.iloc[-1]) > float(d_hist.iloc[-2])

            # Haftalık Tillson T3 & Haftalık EMA34
            df_w = d[["Open", "High", "Low", "Close"]].resample("W-FRI").agg({
                "Open": "first", "High": "max", "Low": "min", "Close": "last",
            }).dropna()
            w_al = False
            w_yesil = False
            w_ust = False
            wt3_val = np.nan
            we34_val = np.nan
            if len(df_w) >= 15:
                wt3_s = hesapla_tillson_t3(df_w, 5, 0.7)
                wt3_val = float(wt3_s.iloc[-1])
                w_pt3_val = float(wt3_s.iloc[-2])
                w_c_last = float(df_w["Close"].iloc[-1])
                if np.isfinite(wt3_val) and np.isfinite(w_pt3_val) and wt3_val > 0:
                    w_yesil = wt3_val > w_pt3_val
                    w_ust = w_c_last > wt3_val
                    w_al = w_yesil and w_ust
                    w_gec_ek = " (Geçici)" if hafta_ici_gecici else ""
                    info["w_t3"] = (f"AL ✓{w_gec_ek}" if w_al else (f"DÖNÜŞTE{w_gec_ek}" if (w_yesil or w_ust) else f"SAT ✗{w_gec_ek}"))
            if len(df_w) >= 35:
                _xwe34 = float(hesapla_ema(df_w["Close"].astype(float), 34).iloc[-1])
                if np.isfinite(_xwe34) and _xwe34 > 0:
                    we34_val = _xwe34

            # 55G Major Pusula & 52 Hafta Araligi
            d_55_x = d.iloc[-55:] if len(d) >= 55 else d
            mp_xu = (float(d_55_x["High"].max()) + float(d_55_x["Low"].min())) / 2.0
            d_252_x = d.iloc[-252:] if len(d) >= 252 else d
            h52_xu = float(d_252_x["High"].max())
            l52_xu = float(d_252_x["Low"].min())

            e34_uzak = (cd - e34) / e34 * 100.0 if e34 > 0 else 0.0
            e200_ok = np.isfinite(e200) and cd > e200
            d_rsi_yuk = bool(len(d) >= 2 and np.isfinite(d["RSI14"].iloc[-1]) and np.isfinite(d["RSI14"].iloc[-2]) and float(d["RSI14"].iloc[-1]) > float(d["RSI14"].iloc[-2]))
            info["d_e34"] = f"{e34_uzak:+.1f}%"
            info["d_e200"] = "E200 ✓" if e200_ok else ("E200 ✗" if np.isfinite(e200) else "—")
            info["st"] = "AL ✓" if st_al else "SAT ✗"
            info["macd"] = "AL ✓" if macd_al else ("TOPARLIYOR" if hist_art else "SAT ✗")
            info["rsi"] = round(rsi_d, 1) if np.isfinite(rsi_d) else None
            adx_egim = "↑" if adx_now > adx_prev3 else "↓"
            info["adx"] = f"{adx_now:.0f} {adx_egim}" if np.isfinite(adx_now) else "—"
            info["atr_pct"] = round(atr_d / cd * 100.0, 2) if (np.isfinite(atr_d) and cd > 0) else None
            e55_x = float(hesapla_ema(d["Close"], 55).iloc[-1])
            st_x_val = float(d_st_val.iloc[-1])
            xu_ref_fiyat = info["fiyat"] if info["fiyat"] else cd
            info["sr"] = hesapla_destek_direnc(
                d,
                xu_ref_fiyat,
                atr_d=atr_d,
                extra_levels=[
                    (e34, "EMA34", 2.4),
                    (e55_x, "EMA55", 1.8),
                    (e200, "EMA200", 2.8),
                    (st_x_val, "ST", 2.2),
                ],
            )

            # Endeks Puanlama (100 üzerinden · 3 Sütun: Trend/Yapı 36 + Günlük Momentum 46 + Güç/RSI 18)
            s_tr_x = (22 if w_al else (10 if (w_yesil or w_ust) else 4)) + (14 if e200_ok else 2)
            s_mo_x = (
                (18 if (cd > e34 and t3_d > pt3_d) else (12 if cd > e34 else 2))
                + (16 if st_al else 2)
                + (12 if macd_al else (7 if hist_art else 2))
            )
            s_gu_x = (
                (10 if (50.0 <= rsi_d <= 70.0) else (6 if 44.0 <= rsi_d < 50.0 else (4 if rsi_d > 70.0 else 2)))
                + (8 if (np.isfinite(adx_now) and adx_now >= 18.0 and pdi_d > mdi_d) else 3)
            )
            eskor = int(max(0, min(100, s_tr_x + s_mo_x + s_gu_x)))
            info["skor"] = eskor
            info["sc"] = [s_tr_x, s_mo_x, s_gu_x]

            # Kısa Vade (4S) BIST 100 Röntgen Analizi
            kv_sk_x = 50
            kv_sigs_x = [0, 0, 0, 0]
            kv_bul_x = []
            rsi4_x = None
            if df_4h is not None and len(df_4h) >= 45:
                try:
                    d4x = df_4h.copy()
                    e34_4x = hesapla_ema(d4x["Close"], 34)
                    t3_4x = hesapla_tillson_t3(d4x, 5, 0.7)
                    _, st4_dir_x = hesapla_supertrend(d4x, period=10, multiplier=3.0)
                    mc4_x, sg4_x, hs4_x = hesapla_macd(d4x["Close"])
                    r4_s = hesapla_rsi_wilder(d4x["Close"], 14)
                    c4_x = float(d4x["Close"].iloc[-1])
                    e34_4v = float(e34_4x.iloc[-1])
                    t3_4v = float(t3_4x.iloc[-1])
                    pt3_4v = float(t3_4x.iloc[-2])
                    st4_al_x = int(st4_dir_x.iloc[-1]) == 1
                    t3_4_ok_x = bool(np.isfinite(t3_4v) and np.isfinite(pt3_4v) and c4_x > t3_4v and t3_4v > pt3_4v)
                    e34_4_ust_x = bool(np.isfinite(e34_4v) and c4_x > e34_4v)
                    mc4_ok_x = bool(float(mc4_x.iloc[-1]) > float(sg4_x.iloc[-1]))
                    r4_v = float(r4_s.iloc[-1])
                    r4_prev = float(r4_s.iloc[-2]) if len(r4_s) >= 2 else r4_v
                    rsi4_x = round(r4_v, 1) if np.isfinite(r4_v) else None
                    kv_sigs_x = [1 if st4_al_x else 0, 1 if t3_4_ok_x else 0, 1 if e34_4_ust_x else 0, 1 if mc4_ok_x else 0]
                    kv_sk_x = (28 if st4_al_x else 0) + (24 if t3_4_ok_x else 0) + (22 if e34_4_ust_x else 0) + (14 if mc4_ok_x else 0)
                    if np.isfinite(r4_v):
                        kv_sk_x += 12 if (50.0 <= r4_v <= 70.0) else (6 if 44.0 <= r4_v < 50.0 else (4 if r4_v > 70.0 else 0))
                    kv_sk_x = int(max(0, min(100, kv_sk_x)))
                    e34_4_pct = (c4_x - e34_4v) / e34_4v * 100.0 if e34_4v > 0 else 0.0
                    if st4_al_x and t3_4_ok_x:
                        kv_bul_x.append(f"4S görünüm pozitif: Supertrend ve T3 ({t3_4v:,.0f}) AL'da.".replace(",", "."))
                    elif st4_al_x or t3_4_ok_x:
                        e34_4_not = f"4S EMA34 ({e34_4v:,.0f}) üstünde kalıcılık korunmalı" if e34_4_ust_x else f"tam teyit için 4S EMA34 ({e34_4v:,.0f}) üstü kapanış izlenmeli"
                        kv_bul_x.append(f"4S geçiş/denge bölgesinde: {'Supertrend AL' if st4_al_x else 'T3 AL'}, {e34_4_not}.".replace(",", "."))
                    else:
                        kv_bul_x.append(f"4S görünüm satıcılı: Supertrend ve T3 SAT'ta; ilk dönüş için 4S T3 ({t3_4v:,.0f}) üstü kapanış beklenmeli.".replace(",", "."))
                    kv_bul_x.append(f"4S EMA34 ({e34_4v:,.0f}) {'üstünde' if e34_4_ust_x else 'altında'} ({e34_4_pct:+.1f}%) · MACD {'AL' if mc4_ok_x else 'SAT'}.".replace(",", "."))
                    if rsi4_x is not None:
                        r4_ok_s = " ↑" if r4_v > r4_prev else " ↓"
                        r4_bolge = "aşırı alım" if r4_v > 70 else ("güçlü alıcı" if r4_v >= 50 else ("aşırı satım" if r4_v < 32 else "zayıf satıcı"))
                        kv_bul_x.append(f"4S RSI {rsi4_x:.1f}{r4_ok_s} {r4_bolge} bölgesinde · 20B 4S getiri {info['getiri_20b']:+.1f}%.")
                except Exception:
                    pass

            # Orta Vade (1G + 1H) BIST 100 Röntgen Analizi
            ov_sk_x = eskor
            ov_sigs_x = [
                2 if w_al else (1 if (w_yesil or w_ust) else 0),
                1 if e200_ok else 0,
                1 if cd > e34 else 0,
                1 if st_al else 0,
            ]
            ov_bul_x = []
            w_lbl_t = f"Haftalık T3 ({wt3_val:,.0f})".replace(",", ".") if np.isfinite(wt3_val) else "Haftalık T3"
            e200_lbl_t = f"1G EMA200 ({e200:,.0f})".replace(",", ".") if np.isfinite(e200) else "1G EMA200"
            if w_al and e200_ok:
                ov_bul_x.append(f"Ana trend güçlü: {w_lbl_t} AL'da ve {e200_lbl_t} üzerinde.")
            elif e200_ok:
                ov_bul_x.append(f"{e200_lbl_t} üzerinde kalınsa da {w_lbl_t} {'dönüş aşamasında' if (w_yesil or w_ust) else 'SAT baskısında'}.")
            elif w_al or w_yesil or w_ust:
                ov_bul_x.append(f"{e200_lbl_t} altında kalınsa da {w_lbl_t} {'AL tarafında' if w_al else 'dönüş aşamasında'}.")
            else:
                ov_bul_x.append(f"Orta vadede baskı sürüyor: {w_lbl_t} ve {e200_lbl_t} altında.")
            ov_bul_x.append(f"1G EMA34 ({e34:,.0f}) {'üstünde' if cd > e34 else 'altında'} ({e34_uzak:+.1f}%) · 1G Supertrend {'AL' if st_al else 'SAT'}.".replace(",", "."))
            if np.isfinite(rsi_d):
                dr_ok_s = " ↑" if d_rsi_yuk else " ↓"
                dr_bolge = "aşırı alım" if rsi_d > 70 else ("güçlü" if rsi_d >= 52 else ("aşırı satım" if rsi_d < 32 else ("zayıf" if rsi_d < 45 else "nötr")))
                ov_bul_x.append(f"1G RSI {rsi_d:.1f}{dr_ok_s} {dr_bolge} · MACD {info['macd']} · ADX {info['adx']} · ATR %{info['atr_pct'] if info['atr_pct'] is not None else '—'}.")

            rsi_txt_x = f"{rsi_d:.0f}" if np.isfinite(rsi_d) else "—"
            notlar = []
            notlar.append("Haftalık Tillson T3 AL'da" if w_al else ("Haftalık Tillson T3 dönüş aşamasında" if (w_yesil or w_ust) else "Haftalık Tillson T3 SAT baskısında"))
            notlar.append(f"Günlük EMA34 {'üstünde' if cd > e34 else 'altında'} ({e34_uzak:+.1f}%)")
            notlar.append("Supertrend AL" if st_al else "Supertrend SAT")
            notlar.append(f"MACD {'pozitif' if macd_al else 'zayıf'}, RSI {rsi_txt_x}")
            info["yorum"] = " · ".join(notlar) + "."

            og_x = []
            orisk_x = []
            if w_al:
                og_x.append("1H T3 AL")
            elif w_yesil or w_ust:
                og_x.append("1H T3 dönüşte")
            else:
                orisk_x.append(f"Haftalık T3 SAT'ta ({wt3_val:,.0f})".replace(",", ".") if np.isfinite(wt3_val) else "Haftalık T3 SAT'ta")
            if e200_ok:
                og_x.append(f"EMA200 üstü ({e200:,.0f})".replace(",", "."))
            elif np.isfinite(e200):
                orisk_x.append(f"EMA200 altında ({e200:,.0f})".replace(",", "."))
            if cd > e34:
                og_x.append(f"1G EMA34 üstü ({e34_uzak:+.1f}%)")
            else:
                orisk_x.append(f"1G EMA34 altında ({e34_uzak:+.1f}%)")
            if st_al:
                og_x.append("1G Supertrend AL")
            else:
                orisk_x.append("1G Supertrend SAT")
            if macd_al:
                og_x.append("MACD AL")
            elif not hist_art:
                orisk_x.append("MACD SAT")
            if kv_sigs_x[0]:
                og_x.append("4S ST AL")
            info["og"] = og_x[:4]
            info["orisk"] = orisk_x[:4]

            if info["skor"] >= 70:
                info["rejim"] = "🟢 GÜÇLÜ (BOĞA)"
                info["rejim_kod"] = "GUCLU"
                info["oz"] = "Endekste ana trend ve momentum güçlü — kırılımlar yüksek olasılıkla çalışır, normal pozisyon boyutuna (%80–100 risk) uygun."
                info["tavsiye"] = "Ana trend ve momentum güçlü; kırılımlar yüksek olasılıkla çalışır, normal pozisyon boyutuna uygun."
            elif info["skor"] >= 45:
                info["rejim"] = "🟡 BEKLEMEDE (TEMKİNLİ)"
                info["rejim_kod"] = "BEKLEMEDE"
                info["oz"] = "Endeks kararsız/düzeltme bölgesinde — yeni alımlarda seçici olun, yalnızca endeksten pozitif ayrışan (RS+) liderlerde kademeli (%50 risk) hareket edin."
                info["tavsiye"] = "Endeks kararsız/düzeltme bölgesinde; yalnızca endeksten pozitif ayrışan (RS+) seçici hisselerde kademeli hareket edin."
            else:
                info["rejim"] = "🔴 ZAYIF (SAVUNMA)"
                info["rejim_kod"] = "ZAYIF"
                info["oz"] = "Endeks teknik baskı altında (Savunma Modu · %25–30 risk) — FATHERPRO İLK10 yalnızca en az bir Supertrend (4S/1G) AL olan ve endeksi güçlü yenen (RS+) liderlere ALIM HAZIR açar."
                info["tavsiye"] = "Endeks teknik baskı altında; FATHERPRO İLK10 Savunma Modunda en az bir Supertrend (4S/1G) AL + (RS ≥ +%3 & Skor ≥ 70, RS ≥ +%1.5 & Skor ≥ 78 veya 2+ Aile & RS ≥ +%1.8 & Skor ≥ 72) şartıyla ALIM HAZIR açılır."

            sr_xu_out = {}
            for sk_k in ("d1", "d2", "r1", "r2"):
                lv_x = info["sr"].get(sk_k)
                if isinstance(lv_x, dict) and lv_x.get("fiyat") is not None:
                    sr_xu_out[sk_k] = {
                        "f": round(float(lv_x["fiyat"]), 2),
                        "p": round(float(lv_x["pct"]), 1),
                        "k": str(lv_x.get("kaynak", "")),
                    }
            info["rg"] = {
                "f": round(float(xu_ref_fiyat), 2),
                "gp": round(float(info["gunluk_yuzde"]), 2) if info["gunluk_yuzde"] is not None else None,
                "e34v": round(e34, 2) if np.isfinite(e34) else None,
                "e200v": round(e200, 2) if np.isfinite(e200) else None,
                "wt3v": round(wt3_val, 2) if np.isfinite(wt3_val) else None,
                "we34v": round(we34_val, 2) if np.isfinite(we34_val) else None,
                "mp": round(mp_xu, 2) if np.isfinite(mp_xu) else None,
                "h52": round(h52_xu, 2) if np.isfinite(h52_xu) else None,
                "l52": round(l52_xu, 2) if np.isfinite(l52_xu) else None,
                "w": info["w_t3"],
                "rsi": rsi4_x,
                "drsi": info["rsi"],
                "sr": sr_xu_out,
                "viz": {
                    "ks": kv_sk_x,
                    "os": ov_sk_x,
                    "k": kv_sigs_x,
                    "o": ov_sigs_x,
                    "kb": kv_bul_x,
                    "ob": ov_bul_x,
                },
            }
    except Exception as e:
        print(f"   [UYARI] XU100 teknik analiz hatasi: {e}")
    return info


# =====================================================================
# 4) 4H İNDİKATÖRLER (DİP + EMA + EK 4 STRATEJİ)
# =====================================================================

def hesapla_ema(seri: pd.Series, periyot: int) -> pd.Series:
    return seri.ewm(span=periyot, adjust=False).mean()


def hesapla_tillson_t3(df: pd.DataFrame, length: int = 5, vfactor: float = 0.7) -> pd.Series:
    """Tillson T3 (5, 0.7) — proFATHER v2 Pine Script (calc_t3(close, 5, 0.7)) ile birebir."""
    src = df["Close"].astype(float)
    e1 = hesapla_ema(src, length)
    e2 = hesapla_ema(e1, length)
    e3 = hesapla_ema(e2, length)
    e4 = hesapla_ema(e3, length)
    e5 = hesapla_ema(e4, length)
    e6 = hesapla_ema(e5, length)
    a = vfactor
    c1 = -(a ** 3)
    c2 = 3.0 * (a ** 2) + 3.0 * (a ** 3)
    c3 = -6.0 * (a ** 2) - 3.0 * a - 3.0 * (a ** 3)
    c4 = 1.0 + 3.0 * a + (a ** 3) + 3.0 * (a ** 2)
    return c1 * e6 + c2 * e5 + c3 * e4 + c4 * e3


def _rsi_pozitif_uyumsuzluk_bul(df: pd.DataFrame):
    """Son 35 barda fiyat daha dusuk dip yaparken RSI daha yuksek dip yapip yukari dondu mu kontrol eder."""
    if df is None or len(df) < 40:
        return False, ""
    last_idx = len(df) - 1
    p1 = df.iloc[last_idx - 35 : last_idx - 9]
    p2 = df.iloc[last_idx - 9 : last_idx + 1]
    if p1.empty or p2.empty:
        return False, ""
    p1_lows = p1["Low"].values.astype(float)
    p2_lows = p2["Low"].values.astype(float)
    if np.all(np.isnan(p1_lows)) or np.all(np.isnan(p2_lows)):
        return False, ""
    pos1 = (last_idx - 35) + int(np.nanargmin(p1_lows))
    pos2 = (last_idx - 9) + int(np.nanargmin(p2_lows))
    if (pos2 - pos1) < 5:
        return False, ""
    l1, l2 = float(df.iloc[pos1]["Low"]), float(df.iloc[pos2]["Low"])
    r1, r2 = float(df.iloc[pos1]["RSI14"]), float(df.iloc[pos2]["RSI14"])
    r_now, r_prev = float(df.iloc[-1]["RSI14"]), float(df.iloc[-2]["RSI14"])
    c_now, o_now = float(df.iloc[-1]["Close"]), float(df.iloc[-1]["Open"])
    if not all(np.isfinite(v) for v in [l1, l2, r1, r2, r_now, r_prev, c_now, o_now]) or min(l1, l2) <= 0:
        return False, ""
    # Iki dip arasinda belirgin ara tepe (bounce) teyidi (tek parca dususu eler)
    ara_high = float(df["High"].iloc[pos1 + 1 : pos2].max())
    ara_rsi = float(df["RSI14"].iloc[pos1 + 1 : pos2].max())
    ara_tepe_ok = (np.isfinite(ara_high) and ara_high >= max(l1, l2) * 1.02) or (np.isfinite(ara_rsi) and ara_rsi >= r1 + 4.0)
    # Dusen bicaga puan vermemek icin RSI yukari donus teyidi + dipten asiri uzaklasmamis olma sarti aranir
    dipten_uzak_pct = (c_now - l2) / l2 * 100.0
    donus_teyit = (r_now > r_prev) and (c_now >= o_now or r_now >= r2 + 1.0) and (dipten_uzak_pct <= 8.0) and (r_now <= 60.0)
    if (l2 < l1 * 0.995) and (r2 >= r1 + DIV_MIN_RSI_ARTIS) and (r1 <= 45.0) and ara_tepe_ok and donus_teyit:
        return True, f"{r1:.0f}→{r2:.0f}"
    return False, ""


def hesapla_macd(close: pd.Series, fast: int = 12, slow: int = 26, sig: int = 9):
    ema_f = hesapla_ema(close, fast)
    ema_s = hesapla_ema(close, slow)
    macd_line = ema_f - ema_s
    sig_line = hesapla_ema(macd_line, sig)
    hist = macd_line - sig_line
    return macd_line, sig_line, hist


def hesapla_atr_wilder(df: pd.DataFrame, period: int = 14) -> pd.Series:
    prev_c = df["Close"].shift(1)
    tr = pd.concat([
        df["High"] - df["Low"],
        (df["High"] - prev_c).abs(),
        (df["Low"] - prev_c).abs(),
    ], axis=1).max(axis=1)
    return tr.ewm(alpha=1.0 / period, min_periods=period, adjust=False).mean()


def hesapla_adx_wilder(df: pd.DataFrame, period: int = 14):
    up_move = df["High"].diff()
    down_move = -df["Low"].diff()
    plus_dm = np.where((up_move > down_move) & (up_move > 0), up_move, 0.0)
    minus_dm = np.where((down_move > up_move) & (down_move > 0), down_move, 0.0)

    atr = hesapla_atr_wilder(df, period).replace(0.0, np.nan)
    plus_di = 100.0 * pd.Series(plus_dm, index=df.index).ewm(alpha=1.0 / period, min_periods=period, adjust=False).mean() / atr
    minus_di = 100.0 * pd.Series(minus_dm, index=df.index).ewm(alpha=1.0 / period, min_periods=period, adjust=False).mean() / atr

    dx = (plus_di - minus_di).abs() / (plus_di + minus_di).replace(0.0, np.nan) * 100.0
    adx = dx.ewm(alpha=1.0 / period, min_periods=period, adjust=False).mean()
    return adx, plus_di, minus_di


def hesapla_mfi(df: pd.DataFrame, period: int = 14) -> pd.Series:
    """Standart Money Flow Index (MFI 14)."""
    tp = (df["High"] + df["Low"] + df["Close"]) / 3.0
    rmf = tp * df["Volume"].fillna(0.0)
    diff = tp.diff()
    pos_mf = rmf.where(diff > 0, 0.0)
    neg_mf = rmf.where(diff < 0, 0.0)
    pos_sum = pos_mf.rolling(period, min_periods=period).sum()
    neg_sum = neg_mf.rolling(period, min_periods=period).sum()
    mfi = pd.Series(np.nan, index=df.index, dtype=float)
    valid = pos_sum.notna() & neg_sum.notna()
    both_zero = valid & (pos_sum == 0) & (neg_sum == 0)
    only_pos = valid & (neg_sum == 0) & (pos_sum > 0)
    normal = valid & (neg_sum > 0)
    mfi.loc[both_zero] = 50.0
    mfi.loc[only_pos] = 100.0
    mfi.loc[normal] = 100.0 - (100.0 / (1.0 + (pos_sum.loc[normal] / neg_sum.loc[normal])))
    return mfi


def hesapla_supertrend(df: pd.DataFrame, period: int = 10, multiplier: float = 3.0):
    """Standart TradingView / Kivanc Supertrend (10, 3.0). Yon: +1=AL (Yesil), -1=SAT (Kirmizi)."""
    hl2 = ((df["High"] + df["Low"]) / 2.0).values.astype(float)
    atr = hesapla_atr_wilder(df, period).values.astype(float)
    upper_basic = hl2 + multiplier * atr
    lower_basic = hl2 - multiplier * atr
    close = df["Close"].values.astype(float)
    n = len(df)

    final_upper = np.copy(upper_basic)
    final_lower = np.copy(lower_basic)
    direction = np.zeros(n, dtype=int)
    st = np.full(n, np.nan)
    initialized = False

    for i in range(1, n):
        if np.isnan(upper_basic[i]) or np.isnan(lower_basic[i]):
            if initialized:
                final_upper[i] = final_upper[i - 1]
                final_lower[i] = final_lower[i - 1]
                direction[i] = direction[i - 1]
                st[i] = st[i - 1]
            continue
        if not initialized:
            final_upper[i] = upper_basic[i]
            final_lower[i] = lower_basic[i]
            direction[i] = 1 if close[i] >= hl2[i] else -1
            initialized = True
        else:
            prev_c = close[i - 1] if np.isfinite(close[i - 1]) else close[i]
            final_upper[i] = (
                upper_basic[i]
                if (upper_basic[i] < final_upper[i - 1] or prev_c > final_upper[i - 1])
                else final_upper[i - 1]
            )
            final_lower[i] = (
                lower_basic[i]
                if (lower_basic[i] > final_lower[i - 1] or prev_c < final_lower[i - 1])
                else final_lower[i - 1]
            )
            if direction[i - 1] == 1:
                direction[i] = -1 if close[i] < final_lower[i] else 1
            else:
                direction[i] = 1 if close[i] > final_upper[i] else -1

        st[i] = final_lower[i] if direction[i] == 1 else final_upper[i]

    return pd.Series(st, index=df.index), pd.Series(direction, index=df.index)


def _gunluk_yuzde_onceki_kapanistan(sym: str, f_canli: float, df_1d_cache: dict, ref_tarih) -> Optional[float]:
    df_d = df_1d_cache.get(sym)
    if df_d is None or df_d.empty or f_canli <= 0:
        return None
    onceki = df_d[df_d.index.date < ref_tarih] if ref_tarih is not None else df_d.iloc[:-1]
    if onceki.empty:
        return None
    prev_c = float(onceki["Close"].iloc[-1])
    if np.isfinite(prev_c) and prev_c > 0:
        return round((f_canli / prev_c - 1.0) * 100.0, 2)
    return None


def fiyat_15m_cek(
    semboller: list,
    df_1d_cache: dict,
    tv_fiyat_map: dict = None,
    saat_etiket: str = "",
    son_islem_gunu=None,
) -> dict:
    """
    Tum aday/takip hisseleri icin taze guncel/kapanis fiyati ve gercek gunluk % degisimi dondurur.
    1) Birincil kaynak: TradingView BIST Scanner (15 dk gecikmeli / 18:27 sonrasi resmi kapanis)
    2) Yedek kaynak: Yahoo Finance 15m (sadece TradingView'da eksik kalan semboller icin, retry destekli)
    """
    if not semboller:
        return {}
    sonuc = {}
    eksikler = []
    tv_map = tv_fiyat_map if isinstance(tv_fiyat_map, dict) else {}

    for sym in sorted(set(semboller)):
        tv_it = tv_map.get(sym)
        if tv_it and tv_it.get("fiyat"):
            f_val = round(float(tv_it["fiyat"]), 2)
            gp_val = tv_it.get("gunluk_pct")
            if gp_val is None:
                gp_val = _gunluk_yuzde_onceki_kapanistan(sym, f_val, df_1d_cache, son_islem_gunu)
            sonuc[sym] = {
                "fiyat": f_val,
                "saat": tv_it.get("saat") or saat_etiket,
                "gunluk_pct": gp_val,
                "kaynak": "TV",
            }
        else:
            eksikler.append(sym)

    if not eksikler:
        return sonuc

    for i in range(0, len(eksikler), BATCH_SIZE):
        batch = eksikler[i : i + BATCH_SIZE]
        tickers = [f"{s}.IS" for s in batch]
        raw = pd.DataFrame()
        for deneme in range(2):
            with contextlib.redirect_stderr(io.StringIO()), contextlib.redirect_stdout(io.StringIO()):
                try:
                    raw = yf.download(
                        tickers=tickers,
                        period="5d",
                        interval="15m",
                        group_by="ticker",
                        auto_adjust=USE_DIV_ADJ,
                        threads=True,
                        progress=False,
                    )
                except Exception:
                    raw = pd.DataFrame()
            if raw is not None and not raw.empty:
                break
            if deneme == 0:
                time.sleep(1.5)

        if raw is None or raw.empty:
            print(f"   [UYARI] Yahoo 15m yedek fiyat indirilemedi ({len(batch)} eksik sembol).")
            continue

        for sym in batch:
            tkr = f"{sym}.IS"
            try:
                if isinstance(raw.columns, pd.MultiIndex):
                    if tkr not in raw.columns.get_level_values(0):
                        continue
                    sub = raw[tkr]
                else:
                    if len(batch) != 1 or sym != batch[0]:
                        continue
                    sub = raw
                if sub is None or sub.empty or "Close" not in sub.columns:
                    continue
                closes = sub["Close"].dropna()
                if closes.empty:
                    continue
                son_fiyat = float(closes.iloc[-1])
                if not np.isfinite(son_fiyat) or son_fiyat <= 0:
                    continue
                idx = closes.index
                if idx.tz is None:
                    idx = idx.tz_localize("UTC")
                idx_ist = idx.tz_convert("Europe/Istanbul")
                son_saat = idx_ist[-1].strftime("%H:%M")
                son_tarih = idx_ist[-1].date()

                gunluk_pct = _gunluk_yuzde_onceki_kapanistan(sym, son_fiyat, df_1d_cache, son_tarih)

                sonuc[sym] = {
                    "fiyat": round(son_fiyat, 2),
                    "saat": son_saat,
                    "gunluk_pct": gunluk_pct,
                    "kaynak": "Yahoo15m",
                }
            except Exception:
                continue
    return sonuc


def hesapla_rsi_wilder(close: pd.Series, periyot: int) -> pd.Series:
    delta = close.diff()
    gain = delta.clip(lower=0.0)
    loss = -delta.clip(upper=0.0)

    avg_gain = gain.ewm(alpha=1.0 / periyot, min_periods=periyot, adjust=False).mean()
    avg_loss = loss.ewm(alpha=1.0 / periyot, min_periods=periyot, adjust=False).mean()

    rs = avg_gain / avg_loss.replace(0.0, np.nan)
    rsi = 100.0 - (100.0 / (1.0 + rs))
    rsi = np.where((avg_loss == 0.0) & (avg_gain > 0.0), 100.0, rsi)
    rsi = np.where((avg_loss == 0.0) & (avg_gain == 0.0), 50.0, rsi)
    return pd.Series(rsi, index=close.index)


def tum_indikatorleri_ekle(df: pd.DataFrame) -> pd.DataFrame:
    out = df.copy()

    hh_h = out["High"].rolling(HIZLI_FIBO_PERIYOT).max()
    ll_h = out["Low"].rolling(HIZLI_FIBO_PERIYOT).min()
    out["HizliFibo"] = hh_h - (hh_h - ll_h) * HIZLI_FIBO_SEVIYE

    hh_a = out["High"].rolling(ANA_FIBO_PERIYOT).max()
    ll_a = out["Low"].rolling(ANA_FIBO_PERIYOT).min()
    out["AnaFibo"] = hh_a - (hh_a - ll_a) * ANA_FIBO_SEVIYE
    out["UstFibo"] = np.maximum(out["HizliFibo"], out["AnaFibo"])

    for p in sorted(set(EMA_PERIYOTLARI) | {9, DIP_EMA_PERIYOT}):
        out[f"EMA{p}"] = hesapla_ema(out["Close"], p)

    ema_kolon = [f"EMA{p}" for p in EMA_PERIYOTLARI]
    out["EMA_UST"] = out[ema_kolon].max(axis=1)
    out["EMA_ALT"] = out[ema_kolon].min(axis=1)
    out["EMA_SIKISMA_YUZDE"] = np.where(
        out["EMA_ALT"] > 0,
        (out["EMA_UST"] - out["EMA_ALT"]) / out["EMA_ALT"] * 100.0,
        np.nan,
    )

    out["RSI14"] = hesapla_rsi_wilder(out["Close"], RSI_PERIYOT)
    out["RSI_EMA"] = hesapla_ema(out["RSI14"], RSI_SINYAL_PERIYOT)
    out["T3"] = hesapla_tillson_t3(out, length=5, vfactor=0.7)
    st_val, st_dir = hesapla_supertrend(out, period=10, multiplier=3.0)
    out["ST_VAL"] = st_val
    out["ST_DIR"] = st_dir
    macd_l, macd_s, macd_h = hesapla_macd(out["Close"])
    out["MACD"] = macd_l
    out["MACD_SIG"] = macd_s
    out["MACD_HIST"] = macd_h
    out["VolSMA"] = out["Volume"].rolling(HACIM_ORT_PERIYOT).mean()

    sma20 = out["Close"].rolling(20).mean()
    std20 = out["Close"].rolling(20).std(ddof=0)
    out["SMA20"] = sma20
    out["BB_UST"] = sma20 + 2.0 * std20
    out["BB_ALT"] = sma20 - 2.0 * std20

    prev_c = out["Close"].shift(1)
    tr = pd.concat([
        out["High"] - out["Low"],
        (out["High"] - prev_c).abs(),
        (out["Low"] - prev_c).abs(),
    ], axis=1).max(axis=1)
    atr20 = tr.rolling(20).mean()
    out["KC_UST"] = sma20 + 1.5 * atr20
    out["KC_ALT"] = sma20 - 1.5 * atr20
    out["SQZ_ON"] = (out["BB_ALT"] > out["KC_ALT"]) & (out["BB_UST"] < out["KC_UST"])

    don_mid = (out["High"].rolling(20).max() + out["Low"].rolling(20).min()) / 2.0
    out["SQZ_MOM"] = (out["Close"] - (don_mid + sma20) / 2.0).rolling(3).mean()

    return out


# =====================================================================
# 5) MOTOR 1 & 2: DİP TARAMA + EMA SIKIŞMA (4S)
# =====================================================================

def dip_tek_mum(df: pd.DataFrame, idx: int) -> dict:
    res = {"Valid": False, "Signal": False}
    if idx < 1 or idx >= len(df):
        return res
    row, prev = df.iloc[idx], df.iloc[idx - 1]
    vals = [
        float(row["Open"]), float(row["Close"]), float(prev["Close"]),
        float(row["HizliFibo"]), float(row["AnaFibo"]), float(row["UstFibo"]),
        float(row[f"EMA{DIP_EMA_PERIYOT}"]), float(prev[f"EMA{DIP_EMA_PERIYOT}"]),
        float(row["RSI14"]),
    ]
    if not all(np.isfinite(v) for v in vals) or min(vals[:8]) <= 0:
        return res
    op, close, prev_close, hf, af, uf, ema_now, ema_prev, rsi = vals
    fibo_fark = abs(hf - af) / ((hf + af) / 2.0) * 100.0
    ust_uzak = (close - uf) / uf * 100.0

    hacim_ok = True
    if ANA_HACIM_FILTRESI_AKTIF:
        vs = float(row["VolSMA"])
        hacim_ok = np.isfinite(vs) and vs > 0 and float(row["Volume"]) >= vs * ANA_HACIM_CARPANI

    mum_ok = (close >= op) and (_mum_kapanis_gucu(row) >= 0.45)

    sinyal = (
        (fibo_fark <= DIP_MAKS_FIBO_FARK_YUZDE)
        and (close > uf)
        and (ust_uzak <= DIP_MAKS_FIBO_USTU_YUZDE)
        and (close > ema_now and prev_close <= ema_prev)
        and (DIP_RSI_ALT <= rsi <= DIP_RSI_UST)
        and mum_ok
        and hacim_ok
    )
    res.update({"Valid": True, "Signal": sinyal, "FiboFark": fibo_fark, "UstUzak": ust_uzak})
    return res


def motor_dip_tarama(df: pd.DataFrame) -> Optional[dict]:
    last_idx = len(df) - 1
    cur = dip_tek_mum(df, last_idx)
    if cur["Valid"] and cur["Signal"]:
        return {"yas": "YENI", "fibo_fark": cur["FiboFark"], "uzak": cur["UstUzak"]}

    prev = dip_tek_mum(df, last_idx - 1)
    if prev["Valid"] and prev["Signal"]:
        row = df.iloc[last_idx]
        op, c, uf, ema, rsi = float(row["Open"]), float(row["Close"]), float(row["UstFibo"]), float(row[f"EMA{DIP_EMA_PERIYOT}"]), float(row["RSI14"])
        if all(np.isfinite(v) and v > 0 for v in [op, c, uf, ema]) and np.isfinite(rsi):
            uzak = (c - uf) / uf * 100.0
            devam_mum_ok = (c >= op) or (_mum_kapanis_gucu(row) >= 0.40)
            if devam_mum_ok and (c > ema) and (c > uf) and (uzak <= DIP_1BAR_MAKS_FIBO_USTU_YUZDE) and (DIP_1BAR_RSI_ALT <= rsi <= DIP_1BAR_RSI_UST):
                return {"yas": "1 BAR ONCE", "fibo_fark": prev["FiboFark"], "uzak": uzak}
    return None


def ema_tek_mum(df: pd.DataFrame, idx: int) -> dict:
    res = {"Valid": False, "Signal": False}
    if idx < 1 or idx >= len(df):
        return res
    row, prev = df.iloc[idx], df.iloc[idx - 1]
    vals = [
        float(row["Open"]), float(row["Close"]), float(prev["Close"]),
        float(row["EMA_UST"]), float(row["EMA_ALT"]), float(prev["EMA_UST"]),
        float(row["EMA_SIKISMA_YUZDE"]), float(row["RSI14"]), float(prev["RSI14"]), float(row["RSI_EMA"]),
    ]
    if not all(np.isfinite(v) for v in vals) or min(vals[1:6]) <= 0:
        return res
    op, c, pc, eu, ea, peu, sik, rsi, prsi, rema = vals
    uzak = (c - eu) / eu * 100.0

    hacim_ok = True
    if ANA_HACIM_FILTRESI_AKTIF:
        vs = float(row["VolSMA"])
        hacim_ok = np.isfinite(vs) and vs > 0 and float(row["Volume"]) >= vs * ANA_HACIM_CARPANI

    sinyal = (
        (sik <= EMA_MAKS_SIKISMA_YUZDE)
        and (c > eu and pc <= peu)
        and (c > op)
        and (_mum_kapanis_gucu(row) >= 0.45)
        and (uzak <= EMA_MAKS_KIRILIM_UZAK_YUZDE)
        and (EMA_RSI_ALT <= rsi <= EMA_RSI_UST)
        and (rsi > prsi)
        and (rsi > rema)
        and hacim_ok
    )
    res.update({"Valid": True, "Signal": sinyal, "Sikisma": sik, "Uzak": uzak})
    return res


def motor_ema_sikisma(df: pd.DataFrame) -> Optional[dict]:
    last_idx = len(df) - 1
    cur = ema_tek_mum(df, last_idx)
    if cur["Valid"] and cur["Signal"]:
        return {"yas": "YENI", "sikisma": cur["Sikisma"], "uzak": cur["Uzak"]}

    prev = ema_tek_mum(df, last_idx - 1)
    if prev["Valid"] and prev["Signal"]:
        row = df.iloc[last_idx]
        op, c, eu, rsi, rema = float(row["Open"]), float(row["Close"]), float(row["EMA_UST"]), float(row["RSI14"]), float(row["RSI_EMA"])
        if all(np.isfinite(v) and v > 0 for v in [op, c, eu]) and np.isfinite(rsi) and np.isfinite(rema):
            uzak = (c - eu) / eu * 100.0
            devam_mum_ok = (c >= op) or (_mum_kapanis_gucu(row) >= 0.40)
            if devam_mum_ok and (c > eu) and (uzak <= EMA_1BAR_MAKS_UZAK_YUZDE) and (EMA_1BAR_RSI_ALT <= rsi <= EMA_1BAR_RSI_UST) and (rsi >= rema):
                return {"yas": "1 BAR ONCE", "sikisma": prev["Sikisma"], "uzak": uzak}
    return None


def ema_dizilim_etiketi(row: pd.Series) -> str:
    e8, e21, e34, e55 = (float(row[f"EMA{p}"]) for p in EMA_PERIYOTLARI)
    if e8 > e21 > e34 > e55:
        return "TAM BOĞA"
    if e8 > e21 and e8 > e34:
        return "TOPARLANMA"
    return "DİP SIKIŞMA"


# =====================================================================
# 6) KARMA TARAMA — İYİLEŞTİRİLMİŞ 4 STRATEJİ (4S)
# =====================================================================

def _mum_kapanis_gucu(row) -> float:
    """Kapanisin mum araligi icindeki konumu (0=en dipte, 1=en tepede)."""
    hi, lo, c = float(row["High"]), float(row["Low"]), float(row["Close"])
    if not all(np.isfinite(v) for v in [hi, lo, c]) or hi <= lo:
        return 0.0
    return (c - lo) / (hi - lo)


def _efektif_rvol(df: pd.DataFrame, kapanis_modu: bool = False) -> float:
    """
    Kapanis taramasinda (tamamlanmis bar) yalnizca son barin gercek RVOL'unu kullanir.
    Seans ici yarim-mumda hacim korlugunu onlemek icin son ve onceki bar RVOL'unun buyugunu dondurur.
    """
    r_cur = 0.0
    r_prev = 0.0
    if len(df) >= 1:
        v0, s0 = float(df["Volume"].iloc[-1]), float(df["VolSMA"].iloc[-1])
        if np.isfinite(v0) and np.isfinite(s0) and s0 > 0:
            r_cur = v0 / s0
    if kapanis_modu:
        return r_cur
    if len(df) >= 2:
        v1, s1 = float(df["Volume"].iloc[-2]), float(df["VolSMA"].iloc[-2])
        if np.isfinite(v1) and np.isfinite(s1) and s1 > 0:
            r_prev = v1 / s1
    return max(r_cur, r_prev)


def motor_trend_pullback(df: pd.DataFrame, kapanis_modu: bool = False) -> Optional[dict]:
    if len(df) < 60:
        return None
    row, prev = df.iloc[-1], df.iloc[-2]
    e55_eski = float(df.iloc[-6]["EMA55"])
    vals = [
        float(row["Open"]), float(row["Close"]), float(row["Low"]),
        float(row["EMA21"]), float(row["EMA34"]), float(row["EMA55"]),
        e55_eski, float(prev["EMA21"]), float(prev["Close"]),
        float(row["RSI14"]), float(prev["RSI14"]),
        float(row["Volume"]), float(row["VolSMA"]),
    ]
    if not all(np.isfinite(v) for v in vals) or min(vals[1], vals[3], vals[4], vals[5], vals[12]) <= 0:
        return None
    op, c, lo, e21, e34, e55, _, pe21, pc, rsi, prsi, vol, vsma = vals

    trend_ok = (e21 > e55) and (e55 > e55_eski) and (c > e55)
    son3_low = float(df["Low"].iloc[-3:].min())
    destek_temas = (son3_low <= e21 * 1.015) and (son3_low >= e55 * 0.99)
    tepki_ok = (c > op) and (c > e21) and ((pc <= pe21 * 1.015) or (lo <= e21 * 1.01))
    kapanis_gucu_ok = _mum_kapanis_gucu(row) >= 0.55
    hacim_ok = _efektif_rvol(df, kapanis_modu=kapanis_modu) >= 0.80
    uzak = (c - e21) / e21 * 100.0
    if trend_ok and destek_temas and tepki_ok and kapanis_gucu_ok and hacim_ok and (0.0 < uzak <= PB_MAKS_EMA21_UZAK_YUZDE) and (45.0 <= rsi <= 65.0) and (rsi > prsi):
        return {"seviye": f"EMA21: {e21:.2f}", "not": f"Güçlü destek tepkisi · +%{uzak:.1f}"}
    return None


def motor_ttm_squeeze(df: pd.DataFrame, kapanis_modu: bool = False) -> Optional[dict]:
    if len(df) < 60:
        return None
    row, prev = df.iloc[-1], df.iloc[-2]
    vals = [
        float(row["Open"]), float(row["Close"]), float(row["SMA20"]), float(row["BB_UST"]),
        float(row["SQZ_MOM"]), float(prev["SQZ_MOM"]), float(row["Volume"]), float(row["VolSMA"]),
        float(row["EMA21"]), float(row["EMA55"]), float(row["RSI14"]),
    ]
    if not all(np.isfinite(v) for v in vals) or min(vals[2], vals[3], vals[7], vals[8], vals[9]) <= 0:
        return None
    op, c, sma20, bb_ust, mom, pmom, vol, vsma, e21, e55, rsi = vals

    sqz_n = int(df["SQZ_ON"].iloc[-5:].sum())
    hx = _efektif_rvol(df, kapanis_modu=kapanis_modu)
    yapi_ok = (c > e21) and (e21 >= e55 * 0.98) and (50.0 <= rsi <= 68.0) and (_mum_kapanis_gucu(row) >= 0.60)
    if sqz_n >= 2 and yapi_ok and (mom > 0 and mom > pmom) and (c > op and c > sma20 and c >= (sma20 + bb_ust) / 2.0 and c <= bb_ust * 1.03) and hx >= SQZ_MIN_HACIM_ORANI:
        durum = "FIRE" if not bool(row["SQZ_ON"]) else "SIKIŞIK ATAK"
        return {"seviye": f"BB Üst: {bb_ust:.2f}", "not": f"Squeeze {sqz_n}B ({durum}) · {hx:.1f}x hacim"}
    return None


def motor_lider_rs(df: pd.DataFrame, xu100_getiri_20: float, kapanis_modu: bool = False) -> Optional[dict]:
    if len(df) < max(RS_DIRENC_PERIYOT + 5, 60):
        return None
    row, prev = df.iloc[-1], df.iloc[-2]
    c_20_once = float(df["Close"].iloc[-(RS_DIRENC_PERIYOT + 1)])
    prev_hh = float(df["High"].iloc[-(RS_DIRENC_PERIYOT + 1):-1].max())
    vals = [
        float(row["Open"]), float(row["Close"]), float(prev["Close"]),
        float(row["EMA21"]), float(row["EMA55"]), float(row["Volume"]), float(row["VolSMA"]),
        float(row["RSI14"]), c_20_once, prev_hh,
    ]
    if not all(np.isfinite(v) for v in vals) or min(vals[1], vals[3], vals[4], vals[6], c_20_once, prev_hh) <= 0:
        return None
    op, c, pc, e21, e55, vol, vsma, rsi, _, _ = vals

    rs_fark = ((c / c_20_once - 1.0) * 100.0) - xu100_getiri_20
    uzak = (c - prev_hh) / prev_hh * 100.0
    hx = _efektif_rvol(df, kapanis_modu=kapanis_modu)
    kalite_ok = (rsi <= 72.0) and (_mum_kapanis_gucu(row) >= 0.60)
    if kalite_ok and (c > prev_hh and pc <= prev_hh and 0.0 < uzak <= 4.0) and (c > op and c > e21 > e55) and hx >= RS_MIN_HACIM_ORANI and rs_fark >= RS_MIN_XU100_FARK:
        return {"seviye": f"Direnç: {prev_hh:.2f}", "not": f"{RS_DIRENC_PERIYOT}B Zirve +%{uzak:.1f} · XU100 +{rs_fark:.1f}%"}
    return None


def motor_akilli_dip_uyumsuzluk(df: pd.DataFrame, kapanis_modu: bool = False) -> Optional[dict]:
    if len(df) < 42:
        return None
    last_idx = len(df) - 1
    p1 = df.iloc[last_idx - 35 : last_idx - 9]
    p2 = df.iloc[last_idx - 9 : last_idx + 1]
    if p1.empty or p2.empty:
        return None

    p1_lows = p1["Low"].values.astype(float)
    p2_lows = p2["Low"].values.astype(float)
    if np.all(np.isnan(p1_lows)) or np.all(np.isnan(p2_lows)):
        return None
    pos1 = (last_idx - 35) + int(np.nanargmin(p1_lows))
    pos2 = (last_idx - 9) + int(np.nanargmin(p2_lows))
    if (pos2 - pos1) < 5:
        return None

    l1, l2 = float(df.iloc[pos1]["Low"]), float(df.iloc[pos2]["Low"])
    r1, r2 = float(df.iloc[pos1]["RSI14"]), float(df.iloc[pos2]["RSI14"])
    row, prev = df.iloc[-1], df.iloc[-2]
    vals = [
        l1, l2, r1, r2, float(row["Open"]), float(row["Close"]), float(prev["Close"]),
        float(prev["High"]), float(row["EMA9"]), float(prev["EMA9"]),
        float(row["RSI14"]), float(prev["RSI14"]), float(row["Volume"]), float(row["VolSMA"]),
    ]
    if not all(np.isfinite(v) for v in vals) or min(l1, l2, vals[5], vals[8], vals[13]) <= 0:
        return None
    _, _, _, _, op, c, pc, ph, e9, pe9, rsi, prsi, vol, vsma = vals

    ara_high = float(df["High"].iloc[pos1 + 1 : pos2].max())
    ara_rsi = float(df["RSI14"].iloc[pos1 + 1 : pos2].max())
    ara_tepe_ok = (np.isfinite(ara_high) and ara_high >= max(l1, l2) * 1.02) or (np.isfinite(ara_rsi) and ara_rsi >= r1 + 4.0)
    uyum_ok = (l2 < l1 * 0.995) and (r2 >= r1 + DIV_MIN_RSI_ARTIS) and (r1 <= 42.0) and ara_tepe_ok
    tetik_ok = (c > op) and ((c > e9 and pc <= pe9) or (c > ph)) and (rsi >= prsi + 1.5) and (rsi <= 58.0)
    kalite_ok = (_mum_kapanis_gucu(row) >= 0.55) and (_efektif_rvol(df, kapanis_modu=kapanis_modu) >= 1.0)
    if uyum_ok and tetik_ok and kalite_ok:
        return {"seviye": f"Dip2: {l2:.2f}", "not": f"RSI Dip {r1:.0f}→{r2:.0f} · Hacimli dönüş"}
    return None


def motor_gunluk_vcp(df_1d: pd.DataFrame, kapanis_modu: bool = False) -> Optional[dict]:
    """
    2) GÜNLÜK VCP — HUNİ TİPİ VOLATİLİTE DARALMASI (MARK MINERVINI):
    - Ana trend sağlıklı (Close > EMA50, EMA21 >= EMA50*0.99, EMA200 altında derin düşüşte değil)
    - Son 20G -> 10G -> 5G aralıkları kademeli daralıyor (r5 <= %8.5, r10 <= r20*0.85, r5 <= r10*0.80)
    - ATR10 <= ATR30 * 0.92 (volatilite sıkışması teyidi)
    - 10 günlük dar kutu tavanını güçlü yeşil mum ve hacimle (≥1.20x & ≥5M ₺) yeni kırıyor (≤%5)
    """
    if df_1d is None or len(df_1d) < 65 or "Volume" not in df_1d.columns:
        return None
    row, prev = df_1d.iloc[-1], df_1d.iloc[-2]
    op, c, pc = float(row["Open"]), float(row["Close"]), float(prev["Close"])
    if not all(np.isfinite(v) for v in [op, c, pc]) or c <= 0 or c <= op:
        return None
    if _mum_kapanis_gucu(row) < 0.55:
        return None

    # Huni tipi daralma (bugun haric son 20 / 10 / 5 gun)
    h20, l20 = float(df_1d["High"].iloc[-21:-1].max()), float(df_1d["Low"].iloc[-21:-1].min())
    h10, l10 = float(df_1d["High"].iloc[-11:-1].max()), float(df_1d["Low"].iloc[-11:-1].min())
    prev_h10 = float(df_1d["High"].iloc[-12:-2].max())
    h5, l5 = float(df_1d["High"].iloc[-6:-1].max()), float(df_1d["Low"].iloc[-6:-1].min())
    if min(l20, l10, l5, h10, prev_h10, h20) <= 0:
        return None

    # Kutu tavan kirilimi kontrolu (dunku mum henuz kutu icinde kalmis olmali + tepeye yakin sag taraf sikismasi)
    if not (c > h10 and pc <= prev_h10 and h10 >= h20 * 0.94):
        return None
    uzak = (c - h10) / h10 * 100.0
    if not (0.0 < uzak <= 5.0):
        return None

    r20 = (h20 - l20) / l20 * 100.0
    r10 = (h10 - l10) / l10 * 100.0
    r5 = (h5 - l5) / l5 * 100.0
    if not (r5 <= 8.5 and r10 <= r20 * 0.85 and r5 <= r10 * 0.80):
        return None

    # Trend + ATR + RSI + Hacim kontrolu
    ema21 = float(hesapla_ema(df_1d["Close"], 21).iloc[-1])
    ema50 = float(hesapla_ema(df_1d["Close"], 50).iloc[-1])
    if not (c > ema50 and ema21 >= ema50 * 0.99):
        return None
    if len(df_1d) >= 150:
        ema200 = float(hesapla_ema(df_1d["Close"], 200).iloc[-1])
        if np.isfinite(ema200) and c < ema200 * 0.97:
            return None

    atr10 = float(hesapla_atr_wilder(df_1d, 10).iloc[-1])
    atr30 = float(hesapla_atr_wilder(df_1d, 30).iloc[-1])
    if not (np.isfinite(atr10) and np.isfinite(atr30) and atr30 > 0 and atr10 <= atr30 * 0.92):
        return None

    rsi_d = float(hesapla_rsi_wilder(df_1d["Close"], 14).iloc[-1])
    if not (np.isfinite(rsi_d) and 50.0 <= rsi_d <= 72.0):
        return None

    vol_son = float(row["Volume"])
    vol_prev = float(prev["Volume"])
    vol_sma = float(df_1d["Volume"].iloc[-21:-1].mean())
    if not (np.isfinite(vol_son) and np.isfinite(vol_sma) and vol_sma > 0):
        return None
    htl_d = (c * vol_son) if kapanis_modu else max(c * vol_son, pc * vol_prev)
    if not np.isfinite(htl_d) or htl_d < 5_000_000:
        return None
    hx_d = (vol_son / vol_sma) if kapanis_modu else (max(vol_son, vol_prev) / vol_sma)
    if hx_d < 1.20:
        return None

    return {
        "seviye": f"VCP Tavan: {h10:.2f}",
        "not": f"1G VCP %{r20:.0f}→%{r10:.0f}→%{r5:.1f} · +%{uzak:.1f} · {hx_d:.1f}x",
    }


def motor_gunluk_uclu_uyanis(df_1d: pd.DataFrame, kapanis_modu: bool = False) -> Optional[dict]:
    """
    3) GÜNLÜK T3 + EMA34 + SUPERTREND ÜÇLÜ UYANIŞI:
    - Haftalık Tillson T3 (5, 0.7) AL'da (Close > W_T3 ve W_T3 yükseliyor)
    - Günlükte fiyat EMA34 + Tillson T3 (yeşil) + Supertrend (10, 3) AL'da
    - Bu üçlü uyum son 1-2 barda YENİ tamamlanmış (eski yorgun trend değil)
    - EMA34'ten +%0 – %5.0 içinde, güçlü yeşil mum, RSI 48–68 ve günlük ≥5M ₺ hacim
    """
    if df_1d is None or len(df_1d) < 65 or "Volume" not in df_1d.columns:
        return None
    row, prev = df_1d.iloc[-1], df_1d.iloc[-2]
    op, c, pc = float(row["Open"]), float(row["Close"]), float(prev["Close"])
    if not all(np.isfinite(v) for v in [op, c, pc]) or c <= 0 or c <= op:
        return None
    if _mum_kapanis_gucu(row) < 0.50:
        return None

    # Hizli EMA34 + T3 on-eleme
    e34_ser = hesapla_ema(df_1d["Close"], 34)
    e34_now = float(e34_ser.iloc[-1])
    if not np.isfinite(e34_now) or e34_now <= 0 or c <= e34_now:
        return None
    uzak = (c - e34_now) / e34_now * 100.0
    if uzak > 5.0:
        return None

    t3_ser = hesapla_tillson_t3(df_1d, 5, 0.7)
    t3_now, t3_p1 = float(t3_ser.iloc[-1]), float(t3_ser.iloc[-2])
    if not (np.isfinite(t3_now) and np.isfinite(t3_p1) and c > t3_now and t3_now > t3_p1):
        return None

    # Gunluk likidite kontrolu (kapanista yalnizca bugunun gercek hacmi)
    vol_son = float(row["Volume"])
    vol_prev = float(prev["Volume"])
    if not np.isfinite(vol_son):
        return None
    htl_d = (c * vol_son) if kapanis_modu else max(c * vol_son, pc * vol_prev)
    if not np.isfinite(htl_d) or htl_d < 5_000_000:
        return None

    rsi_d = float(hesapla_rsi_wilder(df_1d["Close"], 14).iloc[-1])
    if not (np.isfinite(rsi_d) and 48.0 <= rsi_d <= 68.0):
        return None

    # Gunluk Supertrend (10, 3.0) — tum seri uzerinden tutarli hesap
    _, st_dir = hesapla_supertrend(df_1d, period=10, multiplier=3.0)
    if int(st_dir.iloc[-1]) != 1:
        return None

    # Son 1-2 barda yeni uyanis kontrolu (-2 veya -3 barinda ucluden en az biri eksikti)
    def uclu_tam_mi(off: int) -> bool:
        ci = float(df_1d["Close"].iloc[off])
        e34i = float(e34_ser.iloc[off])
        t3i = float(t3_ser.iloc[off])
        t3_prev = float(t3_ser.iloc[off - 1])
        sti = int(st_dir.iloc[off])
        return (ci > e34i) and (ci > t3i) and (t3i > t3_prev) and (sti == 1)

    if uclu_tam_mi(-2) and uclu_tam_mi(-3):
        return None

    # Haftalik Tillson T3 (5, 0.7) AL onayi
    df_w = df_1d[["Open", "High", "Low", "Close"]].resample("W-FRI").agg({
        "Open": "first", "High": "max", "Low": "min", "Close": "last",
    }).dropna()
    if len(df_w) < 15:
        return None
    wt3 = hesapla_tillson_t3(df_w, 5, 0.7)
    if not (float(df_w["Close"].iloc[-1]) > float(wt3.iloc[-1]) and float(wt3.iloc[-1]) > float(wt3.iloc[-2])):
        return None

    return {
        "seviye": f"1G E34: {e34_now:.2f}",
        "not": f"Haftalık T3 AL · 1G E34+T3+ST yeni uyanış (+%{uzak:.1f})",
    }


def motor_gunluk_dipboom(df_1d: pd.DataFrame, kapanis_modu: bool = False) -> Optional[dict]:
    """
    4) DİPBOOM (1G) — DİPTEN PATLAMA ADAYLARI:
    - 3A < -%10, 1A < +%5, 1H %0..+%8 (orta vadede ezilmis, haftalikta yeni donus)
    - 52H dibe uzaklik %0..%30
    - EMA20 < Fiyat < EMA50
    - RSI(14) 45..60, MACD > Signal, ADX(14) 15..30, MFI(14) 50..75
    - Hacim > 30G ort. hacim ve 10G ort. hacim > 30G ort. hacim
    """
    if df_1d is None or len(df_1d) < 70 or "Volume" not in df_1d.columns:
        return None
    c = float(df_1d["Close"].iloc[-1])
    op = float(df_1d["Open"].iloc[-1])
    c_3a = float(df_1d["Close"].iloc[-64])
    c_1a = float(df_1d["Close"].iloc[-22])
    c_1h = float(df_1d["Close"].iloc[-6])
    low_52w = float(df_1d["Low"].iloc[-min(252, len(df_1d)):].min())
    if not all(np.isfinite(v) and v > 0 for v in [c, op, c_3a, c_1a, c_1h, low_52w]):
        return None
    if c < op and _mum_kapanis_gucu(df_1d.iloc[-1]) < 0.45:
        return None

    perf_3a = (c / c_3a - 1.0) * 100.0
    perf_1a = (c / c_1a - 1.0) * 100.0
    perf_1h = (c / c_1h - 1.0) * 100.0
    low52_fark = (c - low_52w) / low_52w * 100.0
    if not (perf_3a < -10.0 and perf_1a < 5.0 and 0.0 <= perf_1h <= 8.0 and 0.0 <= low52_fark <= 30.0):
        return None

    e20 = float(hesapla_ema(df_1d["Close"], 20).iloc[-1])
    e50 = float(hesapla_ema(df_1d["Close"], 50).iloc[-1])
    if not (np.isfinite(e20) and np.isfinite(e50) and e20 < c < e50):
        return None

    rsi_d = float(hesapla_rsi_wilder(df_1d["Close"], 14).iloc[-1])
    if not (np.isfinite(rsi_d) and 45.0 <= rsi_d <= 60.0):
        return None

    macd_s, sig_s, _ = hesapla_macd(df_1d["Close"])
    macd_v, sig_v = float(macd_s.iloc[-1]), float(sig_s.iloc[-1])
    if not (np.isfinite(macd_v) and np.isfinite(sig_v) and macd_v > sig_v):
        return None

    adx_s, _, _ = hesapla_adx_wilder(df_1d, 14)
    adx_v = float(adx_s.iloc[-1])
    if not (np.isfinite(adx_v) and 15.0 <= adx_v <= 30.0):
        return None

    vol_son = float(df_1d["Volume"].iloc[-1])
    vol_prev = float(df_1d["Volume"].iloc[-2])
    vol_sma10 = float(df_1d["Volume"].iloc[-10:].mean()) if kapanis_modu else float(df_1d["Volume"].iloc[-11:-1].mean())
    vol_sma30 = float(df_1d["Volume"].iloc[-30:].mean()) if kapanis_modu else float(df_1d["Volume"].iloc[-31:-1].mean())
    vol_eff = vol_son if kapanis_modu else max(vol_son, vol_prev)
    if not (
        np.isfinite(vol_eff)
        and np.isfinite(vol_sma10)
        and np.isfinite(vol_sma30)
        and vol_sma30 > 0
        and vol_eff > vol_sma30
        and vol_sma10 > vol_sma30
    ):
        return None

    mfi_val = float(hesapla_mfi(df_1d, 14).iloc[-1])
    if not (np.isfinite(mfi_val) and 50.0 <= mfi_val <= 75.0):
        return None

    return {
        "seviye": f"EMA20: {e20:.2f}",
        "not": f"DİPBOOM · 3A {perf_3a:+.1f}% · 52H Dip +%{low52_fark:.1f} · MFI {mfi_val:.0f} · {vol_eff / vol_sma30:.1f}x",
    }


def motor_malibaba(df_1d: pd.DataFrame, gunluk_pct=None, xu100_20g_1d: float = 0.0, kapanis_modu: bool = False) -> Optional[dict]:
    """
    MALİBABA PRO (1G):
    - Gunluk Close, EMA34'e gore -%0.50 .. +%3.50 araliginda
    - Taze gecis: bugun cizgide (-%0.50..%0) veya son 1-3 is gununde EMA34 ustune yeni cikmis
    - Gunluk Close > EMA20
    - Gunluk RSI(14) 50..62 bandinda ve onceki gune gore yukseliyor
    - Tok yesil mum: Close > Open ve kapanis gucu >= 0.65
    - Gunluk yukselis <= +%5.0 (kovalama / tavan engeli)
    - Ek kalite metrikleri & skor (0..80; +20 diger panel onayindan main() icinde eklenir)
    """
    if df_1d is None or len(df_1d) < 40:
        return None
    cur = df_1d.iloc[-1]
    prev = df_1d.iloc[-2]
    c = float(cur["Close"])
    op = float(cur["Open"])
    pc = float(prev["Close"])
    if not all(np.isfinite(v) and v > 0 for v in [c, op, pc]) or c <= op:
        return None
    g_pct_yf = (c / pc - 1.0) * 100.0
    g_pct_eff = float(gunluk_pct) if (isinstance(gunluk_pct, (int, float)) and np.isfinite(gunluk_pct)) else g_pct_yf
    if g_pct_eff > MALIBABA_MAX_GUNLUK_PCT:
        return None
    kg = _mum_kapanis_gucu(cur)
    if kg < MALIBABA_MUM_GUCU_MIN:
        return None

    closes = df_1d["Close"]
    e20_s = hesapla_ema(closes, 20)
    e34_s = hesapla_ema(closes, 34)
    e50_s = hesapla_ema(closes, 50)
    e200_s = hesapla_ema(closes, 200) if len(df_1d) >= 150 else None
    rsi_s = hesapla_rsi_wilder(closes, 14)

    e20 = float(e20_s.iloc[-1])
    e34 = float(e34_s.iloc[-1])
    pe34 = float(e34_s.iloc[-2])
    e50 = float(e50_s.iloc[-1])
    e200 = float(e200_s.iloc[-1]) if e200_s is not None else np.nan
    rsi = float(rsi_s.iloc[-1])
    prsi = float(rsi_s.iloc[-2])
    if not all(np.isfinite(v) for v in [e20, e34, pe34, rsi, prsi]) or e34 <= 0 or e20 <= 0:
        return None

    if c <= e20:
        return None

    fark_pct = (c / e34 - 1.0) * 100.0
    if not (MALIBABA_EMA34_MIN_PCT <= fark_pct <= MALIBABA_EMA34_MAX_PCT):
        return None

    if not (MALIBABA_RSI_ALT <= rsi <= MALIBABA_RSI_UST and rsi > prsi):
        return None

    # Ust uste kac is gunudur EMA34 ustunde?
    ust_gun = 0
    for k in range(len(df_1d) - 1, max(-1, len(df_1d) - 15), -1):
        ck = float(closes.iloc[k])
        ek = float(e34_s.iloc[k])
        if np.isfinite(ck) and np.isfinite(ek) and ck > ek:
            ust_gun += 1
        else:
            break

    # Taze sarti: ya tam cizgide (-0.5..0%) ya da son 1-3 is gununde kirmis olmali
    if fark_pct <= 0.0:
        durum_kod = "CIZGIDE"
        durum_etiket = "ÇİZGİDE"
        oncelik = 2
    elif ust_gun == 1 or pc <= pe34:
        durum_kod = "YENI"
        durum_etiket = "YENİ KIRDI"
        oncelik = 0
    elif ust_gun <= MALIBABA_MAX_GUN:
        durum_kod = "TAZE"
        durum_etiket = f"{ust_gun}. GÜN"
        oncelik = 1
    else:
        return None

    rvol_1g = 0.0
    ciro_1g_m = 0.0
    ciro_20g_m = 0.0
    if "Volume" in df_1d.columns:
        v_son = float(cur["Volume"])
        v_prev = float(prev["Volume"]) if len(df_1d) >= 2 else v_son
        v_eff = v_son if kapanis_modu else max(v_son, v_prev)
        if np.isfinite(v_son) and v_son >= 0:
            ciro_1g_m = round((c * v_son) / 1_000_000.0, 2)
            v_sma20 = float(df_1d["Volume"].iloc[-21:-1].mean()) if len(df_1d) >= 22 else float(df_1d["Volume"].iloc[:-1].mean())
            if np.isfinite(v_sma20) and v_sma20 > 0:
                rvol_1g = round((v_eff if np.isfinite(v_eff) else v_son) / v_sma20, 2)
                ciro_20g_m = round((c * v_sma20) / 1_000_000.0, 1)

    # EMA34 5 gunluk egim (%) ve ok
    e34_5g = float(e34_s.iloc[-6]) if len(e34_s) >= 6 else pe34
    e34_egim = round(((e34 / e34_5g) - 1.0) * 100.0, 2) if (np.isfinite(e34_5g) and e34_5g > 0) else 0.0
    e34_ok = "↗" if e34_egim >= 0.2 else ("↘" if e34_egim <= -0.2 else "→")

    # 1G MACD (12, 26, 9)
    macd_s, sig_s, hist_s = hesapla_macd(closes)
    macd_v, sig_v = float(macd_s.iloc[-1]), float(sig_s.iloc[-1])
    hist_v = float(hist_s.iloc[-1])
    phist_v = float(hist_s.iloc[-2]) if len(hist_s) >= 2 else hist_v
    macd_al = bool(np.isfinite(macd_v) and np.isfinite(sig_v) and macd_v > sig_v)
    macd_hist_up = bool(np.isfinite(hist_v) and np.isfinite(phist_v) and hist_v > phist_v)

    # 1G RS (20 is gunu XU100 farki)
    rs_20g = 0.0
    if len(closes) >= 21:
        c_20 = float(closes.iloc[-21])
        if np.isfinite(c_20) and c_20 > 0:
            rs_20g = round(((c / c_20 - 1.0) * 100.0) - float(xu100_20g_1d), 1)

    # Mini Stop (5G dip) & 60G tepeye gore R:R (60G zirvesini kiran liderlerde 2.5xATR / 52H hedefi kullan)
    stop_5g = float(df_1d["Low"].iloc[-5:].min())
    hi_60g = float(df_1d["High"].iloc[-min(60, len(df_1d)):].max())
    atr_mb = float(hesapla_atr_wilder(df_1d, 14).iloc[-1]) if len(df_1d) >= 16 else (c * 0.03)
    atr_mb = atr_mb if (np.isfinite(atr_mb) and atr_mb > 0) else (c * 0.03)
    hedef_ref = hi_60g
    if (not np.isfinite(hedef_ref)) or hedef_ref <= c * 1.01:
        hi_252 = float(df_1d["High"].iloc[-min(252, len(df_1d)):].max())
        hedef_ref = max(hi_252 if np.isfinite(hi_252) else 0.0, c + 2.5 * atr_mb)
    risk_pct = round(max(0.0, (c - stop_5g) / c * 100.0), 1) if (np.isfinite(stop_5g) and stop_5g > 0) else 0.0
    hedef_60_pct = round(max(0.0, (hedef_ref - c) / c * 100.0), 1) if (np.isfinite(hedef_ref) and hedef_ref > 0) else 0.0
    rr_60g = round(hedef_60_pct / max(risk_pct, 1.5), 1) if hedef_60_pct > 0 else 0.0

    e200_var = bool(np.isfinite(e200) and e200 > 0)
    ema200_ustu = bool(e200_var and c > e200)
    ema50_ustu = bool(np.isfinite(e50) and e50 > 0 and c > e50)
    e50_mesafe_pct = round((e50 / c - 1.0) * 100.0, 1) if (np.isfinite(e50) and e50 > 0) else 0.0
    e50_duvar_yakin = bool((not ema50_ustu) and 0.0 < e50_mesafe_pct < 2.0)

    if ema200_ustu and ema50_ustu:
        trend_not = "EMA50✓ · EMA200✓"
    elif ema200_ustu:
        trend_not = f"EMA200✓ · E50 +{e50_mesafe_pct:.1f}%"
    elif ema50_ustu:
        trend_not = "EMA50✓ · E200 altı" if e200_var else "EMA50✓ · E200 veri az"
    else:
        trend_not = f"E50 +{e50_mesafe_pct:.1f}% · {'E200 altı' if e200_var else 'E200 veri az'}"

    # Taban Puan (0..80; +20 diger panel onayindan main() icinde eklenir)
    p_macd = 20 if macd_al else 0
    p_rs = 20 if rs_20g > 0 else 0
    p_rvol = 15 if rvol_1g >= 0.90 else 0
    p_rr = 15 if rr_60g >= 2.0 else 0
    p_e50 = 10 if (ema50_ustu or e50_mesafe_pct >= 2.0) else 0
    taban_skor = p_macd + p_rs + p_rvol + p_rr + p_e50

    return {
        "_oncelik": oncelik,
        "_durum_kod": durum_kod,
        "_ema200_ustu": ema200_ustu,
        "_ema50_ustu": ema50_ustu,
        "_e50_duvar_yakin": e50_duvar_yakin,
        "_macd_al": macd_al,
        "_macd_hist_up": macd_hist_up,
        "_rs_pos": rs_20g > 0,
        "_taban_skor": taban_skor,
        "_skor_parcalar": f"MACD +{p_macd} · RS +{p_rs} · RVOL +{p_rvol} · R:R +{p_rr} · EMA50 +{p_e50}",
        "DURUM": durum_etiket,
        "UST_GUN": ust_gun,
        "FIYAT": round(c, 2),
        "EMA34": round(e34, 2),
        "EMA34 FARK %": round(fark_pct, 2),
        "EMA34 EGIM %": e34_egim,
        "EMA34 OK": e34_ok,
        "EMA20": round(e20, 2),
        "E50 MESAFE %": e50_mesafe_pct,
        "RSI14": round(rsi, 1),
        "MUM GUCU": round(kg, 2),
        "RVOL 1G": rvol_1g,
        "CIRO 1G (M TL)": ciro_1g_m,
        "CIRO 20G (M TL)": ciro_20g_m,
        "RS 20G": rs_20g,
        "STOP 5G": round(stop_5g, 2) if np.isfinite(stop_5g) else 0.0,
        "RISK %": risk_pct,
        "HEDEF 60G %": hedef_60_pct,
        "RR 60G": rr_60g,
        "TREND": trend_not,
    }


# =====================================================================
# 7) DÜŞEN KIRILIMI (FATHERPRO) & TD SEQUENTIAL (PINE v5 BİREBİR)
# =====================================================================

def check_trend_breakout(df, L, R, include_retest=True):
    if df is None or df.empty:
        return None
    n = len(df)
    if n <= (L + R + 2):
        return None

    highs = df["High"].values.astype(float)
    lows = df["Low"].values.astype(float)
    closes = df["Close"].values.astype(float)
    opens = df["Open"].values.astype(float) if "Open" in df.columns else closes

    pivots_h = []
    for idx in range(L, n - R):
        window = highs[idx - L : idx + R + 1]
        if highs[idx] == np.max(window):
            if pivots_h and (idx - pivots_h[-1][0]) <= R and highs[idx] == pivots_h[-1][1]:
                pivots_h[-1] = (idx, highs[idx])
            else:
                pivots_h.append((idx, highs[idx]))

    if len(pivots_h) < 2:
        return None

    i1, p1 = pivots_h[-2]
    i2, p2 = pivots_h[-1]
    if i2 == i1 or p2 >= p1:
        return None

    slope = (p2 - p1) / (i2 - i1)
    proj_min = p2 + slope * ((n - 1) - i2)
    prev_proj = proj_min - slope
    if not np.isfinite(proj_min) or proj_min <= 0 or not np.isfinite(prev_proj) or prev_proj <= 0:
        return None

    # Orijinal FatherPro dusen kirilimi mantigi: taze kirilim + onayli retest (lineer olcek)
    fresh_bk = (closes[-1] > proj_min and closes[-2] <= prev_proj)
    retest_bk = include_retest and (closes[-2] > prev_proj and closes[-1] >= proj_min and lows[-1] <= proj_min and closes[-1] >= opens[-1])

    if fresh_bk or retest_bk:
        dist_min = ((closes[-1] - proj_min) / proj_min) * 100.0
        if abs(dist_min) <= MAX_DIST:
            return round(float(closes[-1]), 2), round(float(dist_min), 2)
    return None


def td_sequential_tara(df, setup_len=9, compare_bar=4, cd_len=13, use_recycle=True, son_mumu_atla=False):
    if df is None or df.empty:
        return None

    df = df.dropna(subset=["Open", "High", "Low", "Close"]).copy()
    if son_mumu_atla:
        df = df.iloc[:-1]
    if len(df) < 40:
        return None

    highs = df["High"].values.astype(float)
    lows = df["Low"].values.astype(float)
    closes = df["Close"].values.astype(float)
    n = len(df)

    buy_setup_count = 0
    sell_setup_count = 0
    buy_setup_max_th = np.nan
    buy_setup_min_tl = np.nan
    buy_setup_min_tr = np.nan
    sell_setup_min_tl = np.nan
    sell_setup_max_th = np.nan
    sell_setup_max_tr = np.nan

    tdst_res = np.nan
    tdst_supp = np.nan
    setup_stop_dn = np.nan
    setup_stop_up = np.nan

    buy_cd_active = False
    buy_cd_count = 0
    buy_cd8_close = np.nan
    buy_cd_min_tl = np.nan
    buy_cd_min_tr = np.nan
    cd_stop_dn = np.nan
    buy_cd_setup_range = np.nan

    sell_cd_active = False
    sell_cd_count = 0
    sell_cd8_close = np.nan
    sell_cd_max_th = np.nan
    sell_cd_max_tr = np.nan
    cd_stop_up = np.nan
    sell_cd_setup_range = np.nan

    last_buy9_any = -1
    last_sell9_any = -1
    last_buy_cd13 = -1
    last_sell_cd13 = -1

    sig_t_al = False
    sig_9139_al = False

    for i in range(n):
        h, l, c = highs[i], lows[i], closes[i]
        prev_c = closes[i - 1] if i > 0 else c
        th = max(h, prev_c)
        tl = min(l, prev_c)
        tr = th - tl

        buy_cond = (i >= compare_bar) and (c < closes[i - compare_bar])
        sell_cond = (i >= compare_bar) and (c > closes[i - compare_bar])

        if buy_cond:
            buy_setup_count = 1 if buy_setup_count == setup_len else buy_setup_count + 1
            sell_setup_count = 0
            if buy_setup_count == 1:
                buy_setup_max_th, buy_setup_min_tl, buy_setup_min_tr = th, tl, tr
            else:
                buy_setup_max_th = max(buy_setup_max_th, th)
                if tl < buy_setup_min_tl:
                    buy_setup_min_tl, buy_setup_min_tr = tl, tr
        else:
            buy_setup_count = 0

        if sell_cond:
            sell_setup_count = 1 if sell_setup_count == setup_len else sell_setup_count + 1
            buy_setup_count = 0
            if sell_setup_count == 1:
                sell_setup_min_tl, sell_setup_max_th, sell_setup_max_tr = tl, th, tr
            else:
                sell_setup_min_tl = min(sell_setup_min_tl, tl)
                if th > sell_setup_max_th:
                    sell_setup_max_th, sell_setup_max_tr = th, tr
        else:
            sell_setup_count = 0

        buy_perfected = (
            buy_setup_count == setup_len and i >= 3
            and min(lows[i], lows[i - 1]) <= min(lows[i - 2], lows[i - 3])
        )
        sell_perfected = (
            sell_setup_count == setup_len and i >= 3
            and max(highs[i], highs[i - 1]) >= max(highs[i - 2], highs[i - 3])
        )

        td_seq = 0.0
        if buy_setup_count > 0:
            td_seq = -9.1 if buy_perfected else -float(buy_setup_count)
        elif sell_setup_count > 0:
            td_seq = 9.1 if sell_perfected else float(sell_setup_count)

        if buy_setup_count == setup_len:
            tdst_res = buy_setup_max_th
            setup_stop_dn = buy_setup_min_tl - buy_setup_min_tr
            new_buy_range = buy_setup_max_th - buy_setup_min_tl
            should_reset_buy = (
                (not buy_cd_active) or (not use_recycle)
                or (not np.isnan(buy_cd_setup_range) and buy_cd_setup_range > 0 and buy_cd_setup_range <= new_buy_range < buy_cd_setup_range * 1.618)
            )
            if should_reset_buy:
                buy_cd_active, buy_cd_count, buy_cd8_close = True, 0, np.nan
                buy_cd_min_tl, buy_cd_min_tr, buy_cd_setup_range = tl, tr, new_buy_range
            sell_cd_active, sell_cd_count, sell_cd_setup_range = False, 0, np.nan

        if sell_setup_count == setup_len:
            tdst_supp = sell_setup_min_tl
            setup_stop_up = sell_setup_max_th + sell_setup_max_tr
            new_sell_range = sell_setup_max_th - sell_setup_min_tl
            should_reset_sell = (
                (not sell_cd_active) or (not use_recycle)
                or (not np.isnan(sell_cd_setup_range) and sell_cd_setup_range > 0 and sell_cd_setup_range <= new_sell_range < sell_cd_setup_range * 1.618)
            )
            if should_reset_sell:
                sell_cd_active, sell_cd_count, sell_cd8_close = True, 0, np.nan
                sell_cd_max_th, sell_cd_max_tr, sell_cd_setup_range = th, tr, new_sell_range
            buy_cd_active, buy_cd_count, buy_cd_setup_range = False, 0, np.nan

        if buy_cd_active and not np.isnan(tdst_res) and c > tdst_res:
            buy_cd_active, buy_cd_count, buy_cd_setup_range = False, 0, np.nan
        if sell_cd_active and not np.isnan(tdst_supp) and c < tdst_supp:
            sell_cd_active, sell_cd_count, sell_cd_setup_range = False, 0, np.nan

        td_cd = 0.0
        if buy_cd_active and i >= 2:
            if tl < buy_cd_min_tl:
                buy_cd_min_tl, buy_cd_min_tr = tl, tr
            if c <= lows[i - 2]:
                if buy_cd_count < cd_len - 1:
                    buy_cd_count += 1
                    td_cd = -float(buy_cd_count)
                    if buy_cd_count == 8:
                        buy_cd8_close = c
                elif not np.isnan(buy_cd8_close) and l <= buy_cd8_close:
                    buy_cd_count, td_cd = cd_len, -13.1
                    cd_stop_dn = buy_cd_min_tl - buy_cd_min_tr
                    buy_cd_active, buy_cd_setup_range = False, np.nan

        if sell_cd_active and i >= 2:
            if th > sell_cd_max_th:
                sell_cd_max_th, sell_cd_max_tr = th, tr
            if c >= highs[i - 2]:
                if sell_cd_count < cd_len - 1:
                    sell_cd_count += 1
                    td_cd = float(sell_cd_count)
                    if sell_cd_count == 8:
                        sell_cd8_close = c
                elif not np.isnan(sell_cd8_close) and h >= sell_cd8_close:
                    sell_cd_count, td_cd = cd_len, 13.1
                    cd_stop_up = sell_cd_max_th + sell_cd_max_tr
                    sell_cd_active, sell_cd_setup_range = False, np.nan

        if td_seq <= -9.0:
            last_buy9_any = i
        if td_seq >= 9.0:
            last_sell9_any = i
        if td_cd == -13.1:
            last_buy_cd13 = i
        if td_cd == 13.1:
            last_sell_cd13 = i

        if i == n - 1:
            bs_buy9_any = (i - last_buy9_any) if last_buy9_any != -1 else None
            bs_sell9_any = (i - last_sell9_any) if last_sell9_any != -1 else None
            bs_buy_cd13 = (i - last_buy_cd13) if last_buy_cd13 != -1 else None
            bs_sell_cd13 = (i - last_sell_cd13) if last_sell_cd13 != -1 else None

            sig_t_al = (
                bs_buy_cd13 is not None and 0 < bs_buy_cd13 <= 7 and td_seq == 1.0
                and (bs_sell_cd13 is None or bs_sell_cd13 > bs_buy_cd13)
                and (bs_sell9_any is None or bs_sell9_any > bs_buy_cd13)
            )
            sig_9139_al = (
                bs_buy_cd13 is not None and bs_buy9_any is not None
                and (bs_sell_cd13 is None or bs_sell_cd13 > bs_buy_cd13)
                and td_seq == 1.0
                and (bs_buy_cd13 - bs_buy9_any) > 8
                and bs_buy9_any < bs_buy_cd13
                and (bs_sell9_any is None or bs_sell9_any > bs_buy_cd13)
                and bs_buy9_any < 5
            )

    sinyaller = []
    if sig_9139_al:
        sinyaller.append("9-13-9 İDEAL AL")
    if sig_t_al:
        sinyaller.append("T-AL")
    if not sinyaller:
        return None

    return {
        "Sinyal": " + ".join(sinyaller),
        "Son Fiyat": round(float(closes[-1]), 2),
        "Kurulum Stop Alt": round(float(setup_stop_dn), 2) if (not np.isnan(setup_stop_dn) and setup_stop_dn > 0) else None,
        "Sayım Stop Alt": round(float(cd_stop_dn), 2) if (not np.isnan(cd_stop_dn) and cd_stop_dn > 0) else None,
        "Mum Tarihi": str(df.index[-1])[:16],
    }


# =====================================================================
# 8) ANA ÇALIŞTIRMA VE HTML SAYFASI ÜRETİMİ
# =====================================================================

def make_tv_link(sym, interval="D", cls="sym-link", show_rg=True):
    # Tum grafik linkleri dogrudan TradingView GUNLUK (D) periyodunda acilir
    url = f"https://tr.tradingview.com/chart/?symbol=BIST:{sym}&interval=D"
    rg_btn = (
        f'<button type="button" class="rg-mini-btn" title="{sym} Hisse Röntgeni Aç" '
        f'onclick="event.stopPropagation();openRontgen(\'{sym}\')">🔬</button>'
        if show_rg else ""
    )
    return f'<a href="{url}" target="_blank" rel="noopener noreferrer" class="{cls}" onclick="event.stopPropagation()">{sym} ↗</a>{rg_btn}'


def main():
    baslangic = time.time()
    simdi_ist = datetime.now(ZoneInfo("Europe/Istanbul"))
    event_name = os.environ.get("GITHUB_EVENT_NAME", "").strip().lower()
    bugun_tatil = _bist_tatil_mi(simdi_ist.date())
    bugun_yarim = _bist_yarim_gun_mu(simdi_ist.date())

    # 15) BIST resmi tatil gunlerinde ve yarim gun 13:45 sonrasinda otomatik taramayi atla (force_holiday/force_gsheet ile manuel izinli)
    force_holiday = os.environ.get("FORCE_HOLIDAY", "").strip().lower() in ("1", "true", "yes")
    force_gs_env = os.environ.get("FORCE_GSHEET", "").strip().lower() in ("1", "true", "yes")
    if bugun_tatil and (not force_holiday) and (not force_gs_env):
        print(f"[TAKVIM] {simdi_ist.strftime('%d.%m.%Y')} BIST tatil/hafta sonu — otomatik tarama atlandi.")
        return

    if bugun_yarim and (not force_holiday) and (not force_gs_env) and (simdi_ist.hour * 60 + simdi_ist.minute) > (13 * 60 + 45):
        print(f"[TAKVIM] {simdi_ist.strftime('%d.%m.%Y %H:%M')} BIST yarim gun seansi sona erdi — ogleden sonra taramasi atlandi.")
        return

    # 2) Resmi acilis/kapanis + 15 dk TV gecikmesi (delayed_streaming_900) oturmasi icin bekleme korumasi
    # Sabah: 10:15-10:19 arasi baslarsa 10:20:05 TRT beklenir (taze Pazartesi/sabah TV verisi garanti)
    # Normal gun kapanis: 18:09:59 + 15 dk => 18:27:05 TRT | Yarim gun: 12:40 + 15 dk => 12:57:05 TRT
    if not bugun_tatil:
        dk_simdi = simdi_ist.hour * 60 + simdi_ist.minute
        if (10 * 60 + 15) <= dk_simdi < (10 * 60 + 20):
            hedef_ac = simdi_ist.replace(hour=10, minute=20, second=5, microsecond=0)
            bekle_sn = max(0.0, (hedef_ac - simdi_ist).total_seconds())
            if bekle_sn > 0:
                print(f"0) Sabah TV 15dk gecikmesi (10:20 TRT) bekleniyor ({bekle_sn:.0f} sn)...")
                time.sleep(bekle_sn)
                simdi_ist = datetime.now(ZoneInfo("Europe/Istanbul"))
                baslangic = time.time()
        elif bugun_yarim and (12 * 60 + 40) <= dk_simdi < (12 * 60 + 57):
            hedef_kap = simdi_ist.replace(hour=12, minute=57, second=5, microsecond=0)
            bekle_sn = max(0.0, (hedef_kap - simdi_ist).total_seconds())
            if bekle_sn > 0:
                print(f"0) Yarim gun resmi kapanis (12:57 TRT) bekleniyor ({bekle_sn:.0f} sn)...")
                time.sleep(bekle_sn)
                simdi_ist = datetime.now(ZoneInfo("Europe/Istanbul"))
                baslangic = time.time()
        elif (not bugun_yarim) and (18 * 60 + 10) <= dk_simdi < (18 * 60 + 27):
            hedef_kap = simdi_ist.replace(hour=18, minute=27, second=5, microsecond=0)
            bekle_sn = max(0.0, (hedef_kap - simdi_ist).total_seconds())
            if bekle_sn > 0:
                print(f"0) Resmi karanlik oda kapanisi + TV 15dk gecikmesi (18:27 TRT) bekleniyor ({bekle_sn:.0f} sn)...")
                time.sleep(bekle_sn)
                simdi_ist = datetime.now(ZoneInfo("Europe/Istanbul"))
                baslangic = time.time()

    tr_time = simdi_ist.strftime("%d.%m.%Y %H:%M")
    son_islem_gunu = _son_islem_gunu(simdi_ist)
    dk_now = simdi_ist.hour * 60 + simdi_ist.minute
    if bugun_tatil:
        seans_durum = "KAPALI"
    elif bugun_yarim:
        if (10 * 60) <= dk_now < (12 * 60 + 40):
            seans_durum = "ACIK"
        elif (12 * 60 + 40) <= dk_now <= (13 * 60 + 45):
            seans_durum = "KAPANIS"
        else:
            seans_durum = "KAPALI"
    else:
        if (10 * 60) <= dk_now < (18 * 60 + 10):
            seans_durum = "ACIK"
        elif (18 * 60 + 10) <= dk_now <= (19 * 60 + 30):
            seans_durum = "KAPANIS"
        else:
            seans_durum = "KAPALI"

    seans_acik = seans_durum == "ACIK"
    kapanis_modu = not seans_acik
    # TV 15dk gecikmeli oldugu icin bugunun yeni barini yalnizca 10:20 TRT sonrasinda olustur;
    # son_islem_gunu gecmis bir gunse (00:00-09:59 dunun kapanisi veya hafta sonu) Yahoo'nun eksik/NaN biraktigi
    # son kapanis gununu TV OHLCV ile tamamlamaya izin ver.
    tv_yeni_bar_izin = (son_islem_gunu < simdi_ist.date()) or ((not bugun_tatil) and (dk_now >= 10 * 60 + 20))
    # Hafta ici gecici kontrolu: Cuma tatilse Persembe kapanisindan sonra hafta kapanmistir
    kalan_is_gunu = any(
        not _bist_tatil_mi(son_islem_gunu + timedelta(days=offset))
        for offset in range(1, 5 - son_islem_gunu.weekday())
    )
    hafta_ici_gecici = kalan_is_gunu or (seans_acik and not kalan_is_gunu)
    hedef_4s_saat = 10 if ((seans_acik and dk_now < 14 * 60 + 16) or _bist_yarim_gun_mu(son_islem_gunu)) else 14
    tv_4s_izin = (not seans_acik) or tv_yeni_bar_izin

    print("1) XU100 piyasa rejimi ve BIST hisse listesi aliniyor...")
    xu100_info = xu100_bilgileri_al(
        son_islem_gunu=son_islem_gunu,
        tv_yeni_bar_izin=tv_yeni_bar_izin,
        hedef_4s_saat=hedef_4s_saat,
        tv_4s_izin=tv_4s_izin,
        seans_acik=seans_acik,
        hafta_ici_gecici=hafta_ici_gecici,
    )
    xu100_20b = xu100_info["getiri_20b"]
    xu100_20g_1d = xu100_info.get("getiri_20g_1d", 0.0)
    xu100_fiyat = xu100_info["fiyat"]
    xu100_gunluk = xu100_info["gunluk_yuzde"]
    bist_hisseler, kaynak_kod, sektor_map, tv_fiyat_map = get_all_bist_stocks()
    tickers = [f"{s}.IS" for s in bist_hisseler]
    print(
        f"   BIST100 Rejim: {xu100_info['rejim']} ({xu100_info['skor']}/100) | "
        f"Kaynak: {kaynak_kod} | Toplam {len(bist_hisseler)} hisse ({len(sektor_map)} sektor, {len(tv_fiyat_map)} TV OHLCV) bulundu."
    )

    print("2) 1 saatlik veriler indiriliyor (1S & 4S)...")
    data_1h_map = download_in_batches(tickers, period="1y", interval="1h", batch_size=BATCH_SIZE)

    print("3) Gunluk veriler indiriliyor (1G & 1H)...")
    data_1d_map = download_in_batches(tickers, period="2y", interval="1d", batch_size=BATCH_SIZE)

    ana_sonuclar = []
    ek_sonuclar = []
    malibaba_sonuclar = []
    dk_results = {"1S": [], "4S": [], "GÜNLÜK": [], "HAFTALIK": []}
    dk_multi = defaultdict(list)
    td_sonuclar = []
    rsi_haritasi = {}
    skor_verisi_haritasi = {}
    df_1d_cache = {}
    df_4h_elenen_cache = {}
    global_filtre_not = {}
    breadth = {"toplam": 0, "yukselen": 0, "dusen": 0, "yatay": 0, "ema34_ustu": 0, "ema34_n": 0, "st_al": 0, "st_n": 0}
    td_ok_1d = 0
    td_ok_1w = 0
    ok_1h_sayac = 0
    ok_4h_sayac = 0
    ok_1d_sayac = 0
    tamamlanan_gun = 0
    elenen_aylik_30 = 0
    elenen_likidite = 0
    elenen_bolunme = 0
    bolunme_suphe_set = set()

    min_bar_4h = max(max(EMA_PERIYOTLARI), ANA_FIBO_PERIYOT, 35) + 15

    for sym in bist_hisseler:
        tkr = f"{sym}.IS"
        tv_it = tv_fiyat_map.get(sym)
        tv_c = float(tv_it["fiyat"]) if (tv_it and tv_it.get("fiyat")) else None
        df_1h_clean = saatlik_temizle(data_1h_map.get(tkr))
        if df_1h_clean is not None and not df_1h_clean.empty:
            ok_1h_sayac += 1
        df_4h = saatlikten_4s_yap(df_1h_clean)
        if df_4h is not None and not df_4h.empty:
            ok_4h_sayac += 1
        # 1) Tarih + saat kontrolu: 4S bara TV fiyati SADECE son bar son_islem_gunu VE hedef_4s_saat ile eslesiyorsa yazilir
        # (14:30'da Yahoo 14:00 barini henuz acmadiysa kapanmis 10:00 bari ezilmez)
        if (
            df_4h is not None
            and not df_4h.empty
            and tv_c is not None
            and tv_c > 0
            and tv_4s_izin
        ):
            son_4h = df_4h.index[-1]
            if son_4h.date() == son_islem_gunu and son_4h.hour == hedef_4s_saat:
                df_4h.at[son_4h, "Close"] = tv_c
                if tv_c > df_4h.at[son_4h, "High"]:
                    df_4h.at[son_4h, "High"] = tv_c
                if tv_c < df_4h.at[son_4h, "Low"]:
                    df_4h.at[son_4h, "Low"] = tv_c
        df_1d, eklendi = eksik_gunu_tamamla(
            data_1d_map.get(tkr),
            df_1h_clean,
            tv_ohlcv=tv_it,
            hedef_tarih=son_islem_gunu,
            tv_yeni_bar_izin=tv_yeni_bar_izin,
            tv_guncelle_izin=tv_4s_izin,
            seans_acik=seans_acik,
        )
        if eklendi:
            tamamlanan_gun += 1

        # --- BÖLÜNME / BEDELSİZ VERİ GEÇİŞ GÜNÜ KORUMASI (df_1d_cache yazimindan ONCE!) ---
        if tv_4s_izin and tv_it and tv_c is not None and tv_c > 0 and df_1d is not None and len(df_1d) >= 2:
            tv_chg_v = tv_it.get("gunluk_pct")
            if isinstance(tv_chg_v, (int, float)) and np.isfinite(tv_chg_v):
                prev_idx_y = -2 if df_1d.index[-1].date() == son_islem_gunu else -1
                yf_prev_c = float(df_1d["Close"].iloc[prev_idx_y])
                if np.isfinite(yf_prev_c) and yf_prev_c > 0:
                    yf_pct_calc = (tv_c / yf_prev_c - 1.0) * 100.0
                    if abs(float(tv_chg_v) - yf_pct_calc) > 15.0:
                        elenen_bolunme += 1
                        bolunme_suphe_set.add(sym)
                        print(f"   [BOLUNME UYARI] {sym}: TV {float(tv_chg_v):+.1f}% vs YF {yf_pct_calc:+.1f}% — veri gecis suphesiyle bu tur atlandi.")
                        continue

        # 5) df_1d_cache ve gercek 1G kapsama sayaci %30 filtresinden ONCE doldurulur
        if df_1d is not None and not df_1d.empty:
            ok_1d_sayac += 1
            df_1d_cache[sym] = df_1d

        # --- BIST PİYASA GENİŞLİĞİ (MARKET BREADTH — TÜM HİSSELER) ---
        if df_1d is not None and len(df_1d) >= 2:
            c_b0 = float(df_1d["Close"].iloc[-1])
            c_b1 = float(df_1d["Close"].iloc[-2])
            if np.isfinite(c_b0) and np.isfinite(c_b1) and c_b1 > 0:
                breadth["toplam"] += 1
                if c_b0 > c_b1:
                    breadth["yukselen"] += 1
                elif c_b0 < c_b1:
                    breadth["dusen"] += 1
                else:
                    breadth["yatay"] += 1
            if len(df_1d) >= 40:
                e34_b = float(hesapla_ema(df_1d["Close"], 34).iloc[-1])
                if np.isfinite(e34_b) and e34_b > 0:
                    breadth["ema34_n"] += 1
                    if c_b0 > e34_b:
                        breadth["ema34_ustu"] += 1
                _, st_b_dir = hesapla_supertrend(df_1d, period=10, multiplier=3.0)
                breadth["st_n"] += 1
                if int(st_b_dir.iloc[-1]) == 1:
                    breadth["st_al"] += 1

        # --- GLOBAL FİLTRE 1: SON 1 AYDA (21 İŞLEM GÜNÜ) %30+ YÜKSELENLERİ ELE ---
        if df_1d is not None and len(df_1d) >= 22:
            c_son = float(df_1d["Close"].iloc[-1])
            c_1ay = float(df_1d["Close"].iloc[-22])
            if c_1ay > 0 and ((c_son / c_1ay - 1.0) * 100.0) > MAKS_AYLIK_GETIRI_YUZDE:
                ay_get = (c_son / c_1ay - 1.0) * 100.0
                elenen_aylik_30 += 1
                global_filtre_not[sym] = f"🚀 Son 1 ayda +%{ay_get:.1f} (>+%{MAKS_AYLIK_GETIRI_YUZDE:g}) yükseldiği için global tarama dışı"
                if df_4h is not None and len(df_4h) >= min_bar_4h:
                    df_4h_elenen_cache[sym] = df_4h
                continue

        # --- GLOBAL FİLTRE 2: ORTAK LİKİDİTE TABANI (20G ORT. GÜNLÜK CİRO >= 5M TL) ---
        if MIN_GUNLUK_ORT_HACIM_TL > 0 and df_1d is not None and len(df_1d) >= 10:
            if "Volume" not in df_1d.columns:
                elenen_likidite += 1
                global_filtre_not[sym] = "💧 Hacim verisi eksik olduğu için global tarama dışı"
                if df_4h is not None and len(df_4h) >= min_bar_4h:
                    df_4h_elenen_cache[sym] = df_4h
                continue
            dilim_lik = df_1d.iloc[-20:] if (kapanis_modu or len(df_1d) < 21) else df_1d.iloc[-21:-1]
            son20_ciro = (dilim_lik["Close"] * dilim_lik["Volume"]).dropna()
            ort_ciro_tl = float(son20_ciro.mean()) if not son20_ciro.empty else 0.0
            if not np.isfinite(ort_ciro_tl) or ort_ciro_tl < MIN_GUNLUK_ORT_HACIM_TL:
                elenen_likidite += 1
                global_filtre_not[sym] = f"💧 20G ort. ciro {ort_ciro_tl / 1_000_000.0:.1f}M ₺ (< 5M ₺) olduğu için global tarama dışı"
                if df_4h is not None and len(df_4h) >= min_bar_4h:
                    df_4h_elenen_cache[sym] = df_4h
                continue

        # --- PANEL 1 & 4: DİP TARAMA, EMA SIKIŞMA VE KARMA TARAMA (4S + GÜNLÜK) ---
        ana_var = False
        pb_res = sqz_res = rs_res = div_res = None
        k_fiyat = None
        k_rsi = None
        k_rs = 0.0
        k_hx = 0.0
        k_htl_m = 0.0

        if df_4h is not None and len(df_4h) >= min_bar_4h:
            df_ind = tum_indikatorleri_ekle(df_4h)
            cur_row = df_ind.iloc[-1]
            fiyat = float(cur_row["Close"])
            vol_now = float(cur_row["Volume"])
            hacim_tl_ok = (MIN_4H_ISLEM_HACMI_TL <= 0) or (np.isfinite(fiyat * vol_now) and (fiyat * vol_now) >= MIN_4H_ISLEM_HACMI_TL)

            if hacim_tl_ok:
                mum_zamani = tr_time
                vol_sma = float(cur_row["VolSMA"]) if np.isfinite(cur_row["VolSMA"]) else 0.0
                hacim_orani = round(vol_now / vol_sma, 2) if vol_sma > 0 else 0.0
                hacim_tl_m = round((fiyat * vol_now) / 1_000_000.0, 2)
                rsi_val = float(cur_row["RSI14"])
                rsi_ema = float(cur_row["RSI_EMA"])
                if np.isfinite(rsi_val):
                    rsi_haritasi[sym] = round(rsi_val, 2)

                c_20_once = float(df_ind["Close"].iloc[-(RS_DIRENC_PERIYOT + 1)])
                rs_fark = round(((fiyat / c_20_once - 1.0) * 100.0) - xu100_20b, 2) if c_20_once > 0 else 0.0

                k_fiyat, k_rsi, k_rs = fiyat, rsi_val, rs_fark
                k_hx, k_htl_m = round(_efektif_rvol(df_ind, kapanis_modu=kapanis_modu), 2), hacim_tl_m

                # Akilli skorlama icin Tillson T3 (5, 0.7), EMA34, RSI Pozitif Uyumsuzluk ve tamamlanmis bar hacmi
                if len(df_ind) >= 6:
                    prev_row = df_ind.iloc[-2]
                    prev2_row = df_ind.iloc[-3]
                    prev_vol = float(prev_row["Volume"]) if np.isfinite(prev_row["Volume"]) else 0.0
                    prev_vsma = float(prev_row["VolSMA"]) if np.isfinite(prev_row["VolSMA"]) else 0.0
                    prev_hx = round(prev_vol / prev_vsma, 2) if prev_vsma > 0 else 0.0
                    prev_htl_m = round((float(prev_row["Close"]) * prev_vol) / 1_000_000.0, 2) if np.isfinite(prev_row["Close"]) else 0.0
                    k_htl_m = hacim_tl_m if kapanis_modu else max(hacim_tl_m, prev_htl_m)
                    div_var, div_metin = _rsi_pozitif_uyumsuzluk_bul(df_ind)
                    sqz_son5 = int(df_ind["SQZ_ON"].iloc[-5:].sum()) >= 2 if "SQZ_ON" in df_ind.columns else False
                    ema_sik_son3 = bool((df_ind["EMA_SIKISMA_YUZDE"].iloc[-3:] <= 2.5).any()) if "EMA_SIKISMA_YUZDE" in df_ind.columns else False
                    skor_verisi_haritasi[sym] = {
                        "close": fiyat,
                        "prev_close": float(prev_row["Close"]),
                        "open": float(cur_row["Open"]),
                        "kapanis_gucu": _mum_kapanis_gucu(cur_row),
                        "ema34": float(cur_row["EMA34"]),
                        "prev_ema34": float(prev_row["EMA34"]),
                        "ema34_eski": float(df_ind.iloc[-5]["EMA34"]),
                        "t3": float(cur_row["T3"]),
                        "prev_t3": float(prev_row["T3"]),
                        "prev2_t3": float(prev2_row["T3"]),
                        "st_val": float(cur_row["ST_VAL"]),
                        "st_dir": int(cur_row["ST_DIR"]),
                        "prev_st_dir": int(prev_row["ST_DIR"]),
                        "macd": float(cur_row["MACD"]),
                        "macd_sig": float(cur_row["MACD_SIG"]),
                        "macd_hist": float(cur_row["MACD_HIST"]),
                        "prev_macd_hist": float(prev_row["MACD_HIST"]),
                        "rsi": rsi_val,
                        "prev_rsi": float(prev_row["RSI14"]) if np.isfinite(prev_row["RSI14"]) else rsi_val,
                        "rsi_ema": rsi_ema,
                        "hacim_orani": hacim_orani,
                        "prev_hacim_orani": prev_hx,
                        "hacim_tl_m": hacim_tl_m,
                        "prev_hacim_tl_m": prev_htl_m,
                        "rs_fark": rs_fark,
                        "div_var": div_var,
                        "div_metin": div_metin,
                        "sqz_son5": sqz_son5,
                        "ema_sik_son3": ema_sik_son3,
                        "son5_low": float(df_ind["Low"].iloc[-5:].min()),
                    }

                dip_res = motor_dip_tarama(df_ind)
                ema_res = motor_ema_sikisma(df_ind)
                ana_var = (dip_res is not None) or (ema_res is not None)

                if ana_var:
                    cifte = (dip_res is not None) and (ema_res is not None)
                    if cifte:
                        tip, ad = "CIFTE_ONAY", "ÇİFTE ONAY"
                        yeni_var = (dip_res["yas"] == "YENI") or (ema_res["yas"] == "YENI")
                        yas = "YENI" if yeni_var else "1 BAR ONCE"
                        uzak = min(dip_res["uzak"], ema_res["uzak"])
                        onc = 0 if yeni_var else 1
                    elif dip_res is not None:
                        tip, ad, yas, uzak = "DIP", "DİP TARAMA", dip_res["yas"], dip_res["uzak"]
                        onc = 2 if yas == "YENI" else 4
                    else:
                        tip, ad, yas, uzak = "EMA", "EMA SIKIŞMA", ema_res["yas"], ema_res["uzak"]
                        onc = 3 if yas == "YENI" else 5

                    hf, af, uf = float(cur_row["HizliFibo"]), float(cur_row["AnaFibo"]), float(cur_row["UstFibo"])
                    guncel_ff = abs(hf - af) / ((hf + af) / 2.0) * 100.0 if (hf + af) > 0 else 0.0

                    ana_sonuclar.append({
                        "_oncelik": onc, "_tip": tip, "SEMBOL": sym, "MUM ZAMANI": mum_zamani,
                        "STRATEJI": ad, "SINYAL YASI": yas,
                        "DIP DURUM": dip_res["yas"] if dip_res else "-",
                        "EMA DURUM": ema_res["yas"] if ema_res else "-",
                        "FIYAT": round(fiyat, 2), "UST FIBO": round(uf, 2),
                        "FIBO FARK %": round(dip_res["fibo_fark"] if dip_res else guncel_ff, 2),
                        "EMA34": round(float(cur_row["EMA34"]), 2),
                        "EMA ALT": round(float(cur_row["EMA_ALT"]), 2),
                        "EMA UST": round(float(cur_row["EMA_UST"]), 2),
                        "EMA SIKISMA %": round(ema_res["sikisma"] if ema_res else float(cur_row["EMA_SIKISMA_YUZDE"]), 2),
                        "EMA DIZILIM": ema_dizilim_etiketi(cur_row),
                        "KIRILIM UZAK %": round(uzak, 2),
                        "RSI14": round(rsi_val, 2), "RSI EMA9": round(rsi_ema, 2),
                        "HACIM ORANI": hacim_orani, "4H HACIM (M TL)": hacim_tl_m,
                    })

                prev_htl_karma = (float(df_ind.iloc[-2]["Close"]) * float(df_ind.iloc[-2]["Volume"])) if len(df_ind) >= 2 else 0.0
                son_htl_karma = (fiyat * vol_now) if np.isfinite(fiyat * vol_now) else 0.0
                karma_hacim_val = son_htl_karma if kapanis_modu else max(son_htl_karma, prev_htl_karma if np.isfinite(prev_htl_karma) else 0.0)
                karma_hacim_ok = karma_hacim_val >= KARMA_MIN_4H_HACIM_TL
                if karma_hacim_ok:
                    pb_res = motor_trend_pullback(df_ind, kapanis_modu=kapanis_modu)
                    sqz_res = motor_ttm_squeeze(df_ind, kapanis_modu=kapanis_modu)
                    rs_res = motor_lider_rs(df_ind, xu100_20b, kapanis_modu=kapanis_modu)
                    div_res = motor_akilli_dip_uyumsuzluk(df_ind, kapanis_modu=kapanis_modu)

        # Günlük VCP, 1G Üçlü Uyanış ve DİPBOOM 4S verisine bağımlı olmadan her hissede çalışır
        vcp_res = motor_gunluk_vcp(df_1d, kapanis_modu=kapanis_modu)
        uclu_res = motor_gunluk_uclu_uyanis(df_1d, kapanis_modu=kapanis_modu)
        dipboom_res = motor_gunluk_dipboom(df_1d, kapanis_modu=kapanis_modu)
        mb_tv_pct = tv_it.get("gunluk_pct") if tv_it else None
        mb_res = motor_malibaba(df_1d, gunluk_pct=mb_tv_pct, xu100_20g_1d=xu100_20g_1d, kapanis_modu=kapanis_modu)
        if mb_res:
            if sym not in rsi_haritasi and np.isfinite(mb_res["RSI14"]):
                rsi_haritasi[sym] = round(float(mb_res["RSI14"]), 2)
            malibaba_sonuclar.append({
                "SEMBOL": sym,
                "MUM ZAMANI": tr_time,
                **mb_res,
            })

        bulunanlar = []
        if pb_res:
            bulunanlar.append(("PB", "TREND PULLBACK", pb_res))
        if sqz_res:
            bulunanlar.append(("SQZ", "TTM SQUEEZE", sqz_res))
        if rs_res:
            bulunanlar.append(("RS", "LİDER HİSSE (RS)", rs_res))
        if div_res:
            bulunanlar.append(("DIV", "AKILLI DİP", div_res))
        if vcp_res:
            bulunanlar.append(("VCP", "VCP PATLAMA (1G)", vcp_res))
        if uclu_res:
            bulunanlar.append(("UCLU", "1G ÜÇLÜ UYANIŞ", uclu_res))
        if dipboom_res:
            bulunanlar.append(("DIPBOOM", "DİPBOOM (1G)", dipboom_res))

        if bulunanlar:
            if k_fiyat is None and df_1d is not None and not df_1d.empty:
                k_fiyat = float(df_1d["Close"].iloc[-1])
                k_rsi = float(hesapla_rsi_wilder(df_1d["Close"], 14).iloc[-1])
                if np.isfinite(k_rsi):
                    rsi_haritasi[sym] = round(k_rsi, 2)
                if "Volume" in df_1d.columns:
                    v_d = float(df_1d["Volume"].iloc[-1])
                    k_htl_m = round((k_fiyat * v_d) / 1_000_000.0, 2) if np.isfinite(v_d) else 0.0
                    v_sma_d = float(df_1d["Volume"].iloc[-21:-1].mean()) if len(df_1d) >= 22 else 0.0
                    k_hx = round(v_d / v_sma_d, 2) if (np.isfinite(v_sma_d) and v_sma_d > 0) else 0.0

            ek_sonuclar.append({
                "_adet": len(bulunanlar), "_ana_var": ana_var,
                "_pb": pb_res is not None, "_sqz": sqz_res is not None,
                "_rs": rs_res is not None, "_div": div_res is not None,
                "_vcp": vcp_res is not None, "_uclu": uclu_res is not None,
                "_dipboom": dipboom_res is not None,
                "SEMBOL": sym, "MUM ZAMANI": tr_time,
                "STRATEJILER": " + ".join(x[1] for x in bulunanlar),
                "FIYAT": round(float(k_fiyat), 2),
                "KRITIK SEVIYE": " | ".join(x[2]["seviye"] for x in bulunanlar),
                "RSI14": round(float(k_rsi), 2) if (k_rsi is not None and np.isfinite(k_rsi)) else 0.0,
                "XU100 FARK (20B %)": k_rs,
                "HACIM ORANI": k_hx, "4H HACIM (M TL)": k_htl_m,
                "DETAY": " · ".join(x[2]["not"] for x in bulunanlar),
            })

        # --- PANEL 2: DÜŞEN KIRILIMI (1S, 4S, 1G, 1H) ---
        if df_1h_clean is not None:
            r1 = check_trend_breakout(df_1h_clean, 55, 21, include_retest=INCLUDE_RETEST)
            if r1:
                dk_results["1S"].append({"Hisse": sym, "Fiyat": r1[0], "Uzaklık": r1[1]})
                dk_multi[sym].append("1S")

        if df_4h is not None:
            r4 = check_trend_breakout(df_4h, 55, 21, include_retest=INCLUDE_RETEST)
            if r4:
                dk_results["4S"].append({"Hisse": sym, "Fiyat": r4[0], "Uzaklık": r4[1]})
                dk_multi[sym].append("4S")

        df_1w = None
        if df_1d is not None:
            rd = check_trend_breakout(df_1d, 34, 13, include_retest=INCLUDE_RETEST)
            if rd:
                dk_results["GÜNLÜK"].append({"Hisse": sym, "Fiyat": rd[0], "Uzaklık": rd[1]})
                dk_multi[sym].append("GÜNLÜK")

            w_agg = {"Open": "first", "High": "max", "Low": "min", "Close": "last"}
            if "Volume" in df_1d.columns:
                w_agg["Volume"] = "sum"
            df_1w = df_1d.resample("W-FRI").agg(w_agg).dropna(subset=["Open", "High", "Low", "Close"])
            rw = check_trend_breakout(df_1w, 5, 2, include_retest=INCLUDE_RETEST)
            if rw:
                dk_results["HAFTALIK"].append({"Hisse": sym, "Fiyat": rw[0], "Uzaklık": rw[1]})
                dk_multi[sym].append("HAFTALIK")

        # --- PANEL 3: TD SEQUENTIAL (GÜNLÜK & HAFTALIK) ---
        if df_1d is not None and len(df_1d) >= 40:
            td_ok_1d += 1
            atla_1d = SADECE_KAPANMIS_MUM and seans_acik and (df_1d.index[-1].date() == simdi_ist.date())
            res_d = td_sequential_tara(df_1d, use_recycle=USE_RECYCLE, son_mumu_atla=atla_1d)
            if res_d:
                td_sonuclar.append({"Hisse": sym, "Periyot": "Günlük", **res_d})

        if df_1w is not None and len(df_1w) >= 40:
            td_ok_1w += 1
            atla_1w = SADECE_KAPANMIS_MUM and hafta_ici_gecici
            res_w = td_sequential_tara(df_1w, use_recycle=USE_RECYCLE, son_mumu_atla=atla_1w)
            if res_w:
                td_sonuclar.append({"Hisse": sym, "Periyot": "Haftalık", **res_w})

    gecen_sure = time.time() - baslangic

    ana_df = pd.DataFrame(ana_sonuclar).sort_values(by=["_oncelik", "KIRILIM UZAK %", "EMA SIKISMA %"]).reset_index(drop=True) if ana_sonuclar else pd.DataFrame()
    ek_df = pd.DataFrame(ek_sonuclar).sort_values(by=["_ana_var", "_adet", "HACIM ORANI"], ascending=[False, False, False]).reset_index(drop=True) if ek_sonuclar else pd.DataFrame()
    if malibaba_sonuclar:
        # Diger panellerden (4S EMA/Dip, Dusen, TD, Karma) gelen onaylari topla (+20 puan)
        mb_diger_map = defaultdict(list)
        if not ana_df.empty:
            for _, r_a in ana_df.iterrows():
                s_a = str(r_a["SEMBOL"]).strip().upper()
                st_a = str(r_a.get("STRATEJI", "")).strip()
                if "ÇİFTE" in st_a.upper() or "CIFTE" in st_a.upper():
                    mb_diger_map[s_a].append("Çifte Onay")
                elif "EMA" in st_a.upper():
                    mb_diger_map[s_a].append("EMA Sıkışma")
                else:
                    mb_diger_map[s_a].append("Dip Tarama")
        for tf_k, tf_lbl in (("HAFTALIK", "Düşen 1H"), ("GÜNLÜK", "Düşen 1G"), ("4S", "Düşen 4S"), ("1S", "Düşen 1S")):
            for it_d in dk_results.get(tf_k, []):
                mb_diger_map[str(it_d["Hisse"]).strip().upper()].append(tf_lbl)
        for r_t in td_sonuclar:
            mb_diger_map[str(r_t["Hisse"]).strip().upper()].append("TD 1H" if r_t["Periyot"] == "Haftalık" else "TD 1G")
        if not ek_df.empty:
            for _, r_e in ek_df.iterrows():
                s_e = str(r_e["SEMBOL"]).strip().upper()
                for st_e in str(r_e.get("STRATEJILER", "")).split("+"):
                    st_e = st_e.strip()
                    if st_e:
                        kisa_e = (
                            "Pullback" if "PULLBACK" in st_e.upper() else
                            "Squeeze" if "SQUEEZE" in st_e.upper() else
                            "Lider RS" if "LİDER" in st_e.upper() or "LIDER" in st_e.upper() else
                            "Akıllı Dip" if "AKILLI" in st_e.upper() else
                            "VCP" if "VCP" in st_e.upper() else
                            "1G Üçlü" if "ÜÇLÜ" in st_e.upper() or "UCLU" in st_e.upper() else
                            "DİPBOOM" if "DİPBOOM" in st_e.upper() or "DIPBOOM" in st_e.upper() else
                            st_e
                        )
                        mb_diger_map[s_e].append(kisa_e)

        for mb_it in malibaba_sonuclar:
            s_mb = str(mb_it["SEMBOL"]).strip().upper()
            onay_raw = list(dict.fromkeys(mb_diger_map.get(s_mb, [])))
            p_diger = 20 if onay_raw else 0
            toplam_skor = int(mb_it["_taban_skor"]) + p_diger
            mb_it["SKOR"] = toplam_skor
            mb_it["_diger_onay"] = bool(onay_raw)
            mb_it["DIGER ONAY"] = " · ".join(onay_raw[:3]) + ("+" if len(onay_raw) > 3 else "")
            mb_it["DERECE"] = "A+" if toplam_skor >= 75 else ("A" if toplam_skor >= 55 else "B")
            mb_it["SKOR_DETAY"] = f"{mb_it['_skor_parcalar']} · Diğer Panel +{p_diger}"

        malibaba_df = pd.DataFrame(malibaba_sonuclar).sort_values(
            by=["SKOR", "_oncelik", "RR 60G", "MUM GUCU"],
            ascending=[False, True, False, False],
        ).reset_index(drop=True)
    else:
        malibaba_df = pd.DataFrame()

    # --- TAZE GÜNCEL FİYAT VE İLK TESPİT HAFIZASI (STATE.JSON) ---
    prev_state, prev_tg_state = onceki_durum_yukle()
    aday_set = set()
    if not ana_df.empty:
        aday_set.update(ana_df["SEMBOL"].astype(str).tolist())
    if not ek_df.empty:
        aday_set.update(ek_df["SEMBOL"].astype(str).tolist())
    if not malibaba_df.empty:
        aday_set.update(malibaba_df["SEMBOL"].astype(str).tolist())
    for tf_items in dk_results.values():
        aday_set.update(str(it["Hisse"]) for it in tf_items)
    for r in td_sonuclar:
        aday_set.add(str(r["Hisse"]))
    aday_semboller = sorted(aday_set)

    # 13) Tarama sonunda TV fiyat anlik goruntusunu tazele (2 dk onceki bayat fiyat kullanilmasin)
    try:
        _, _, taze_tv_map = tv_bist_tarama_cek(retries=2)
        if len(taze_tv_map) >= 150:
            tv_fiyat_map = taze_tv_map
    except Exception as e:
        print(f"   [UYARI] Tarama sonu TV fiyat tazeleme basarisiz (baslangic verisi kullaniliyor): {e}")

    print(f"4) {len(aday_semboller)} aday hisse icin taze guncel/kapanis fiyati ve MTF analiz yapiliyor...")
    fiyat_15m_map = fiyat_15m_cek(
        aday_semboller,
        df_1d_cache,
        tv_fiyat_map=tv_fiyat_map,
        saat_etiket=tr_time[-5:],
        son_islem_gunu=son_islem_gunu,
    )

    kapsama = {
        "toplam": len(bist_hisseler),
        "ok_1h": ok_1h_sayac,
        "ok_4h": ok_4h_sayac,
        "ok_1d": ok_1d_sayac,
        "tv_n": len(tv_fiyat_map),
        "kaynak_kod": kaynak_kod,
    }
    print(
        f"   [KAPSAMA] Kaynak: {kaynak_kod} | 1S: {ok_1h_sayac}/{len(bist_hisseler)} | "
        f"4S: {ok_4h_sayac}/{len(bist_hisseler)} | 1G: {ok_1d_sayac}/{len(bist_hisseler)} | TV Fiyat: {len(tv_fiyat_map)}/{len(bist_hisseler)}"
    )

    new_state = {}
    new_tg_state = {}
    korunan_sayac = 0

    def _canli_veya(sym_k: str, fallback_f: float) -> float:
        f15 = fiyat_15m_map.get(sym_k)
        return float(f15["fiyat"]) if (f15 and f15.get("fiyat")) else float(fallback_f)

    # 1) ANA TARAMA ilk tespit saati & fiyati
    if not ana_df.empty:
        for i in range(len(ana_df)):
            s = str(ana_df.at[i, "SEMBOL"]).strip().upper()
            anahtar = f"ANA:{s}"
            if anahtar in prev_state:
                korunan_sayac += 1
            ilk_s, ilk_f = _ilk_tespit_coz(prev_state, new_state, anahtar, tr_time, _canli_veya(s, ana_df.at[i, "FIYAT"]))
            ana_df.at[i, "MUM ZAMANI"] = ilk_s
            ana_df.at[i, "FIYAT"] = ilk_f

    # 2) DÜŞEN KIRILIMI ilk tespit saati & fiyati (periyot bazli)
    for tf_ad in ("1S", "4S", "GÜNLÜK", "HAFTALIK"):
        for it in dk_results.get(tf_ad, []):
            s = str(it["Hisse"]).strip().upper()
            anahtar = f"DK_{tf_ad}:{s}"
            if anahtar in prev_state:
                korunan_sayac += 1
            ilk_s, ilk_f = _ilk_tespit_coz(prev_state, new_state, anahtar, tr_time, _canli_veya(s, it["Fiyat"]))
            it["İlk Tespit"] = ilk_s
            it["Fiyat"] = ilk_f

    # 3) TD SEQUENTIAL ilk tespit saati & fiyati (periyot bazli: 1G & 1H)
    for r in td_sonuclar:
        s = str(r["Hisse"]).strip().upper()
        per_k = "1G" if r["Periyot"] == "Günlük" else "1H"
        anahtar = f"TD_{per_k}:{s}"
        if anahtar in prev_state:
            korunan_sayac += 1
        ilk_s, ilk_f = _ilk_tespit_coz(prev_state, new_state, anahtar, tr_time, _canli_veya(s, r["Son Fiyat"]))
        r["İlk Tespit"] = ilk_s
        r["Son Fiyat"] = ilk_f

    # 4) KARMA TARAMA ilk tespit saati & fiyati
    if not ek_df.empty:
        for i in range(len(ek_df)):
            s = str(ek_df.at[i, "SEMBOL"]).strip().upper()
            anahtar = f"KARMA:{s}"
            if anahtar in prev_state:
                korunan_sayac += 1
            ilk_s, ilk_f = _ilk_tespit_coz(prev_state, new_state, anahtar, tr_time, _canli_veya(s, ek_df.at[i, "FIYAT"]))
            ek_df.at[i, "MUM ZAMANI"] = ilk_s
            ek_df.at[i, "FIYAT"] = ilk_f

    # 5) MALİBABA ilk tespit saati & fiyati
    if not malibaba_df.empty:
        mb_yeni_list = []
        for i in range(len(malibaba_df)):
            s = str(malibaba_df.at[i, "SEMBOL"]).strip().upper()
            anahtar = f"MALIBABA:{s}"
            mb_yeni = bool(prev_state) and (anahtar not in prev_state)
            if anahtar in prev_state:
                korunan_sayac += 1
            ilk_s, ilk_f = _ilk_tespit_coz(prev_state, new_state, anahtar, tr_time, _canli_veya(s, malibaba_df.at[i, "FIYAT"]))
            malibaba_df.at[i, "MUM ZAMANI"] = ilk_s
            malibaba_df.at[i, "FIYAT"] = ilk_f
            mb_yeni_list.append(mb_yeni)
        malibaba_df["_yeni_mb"] = mb_yeni_list

    # --- ORTAK ÇIKANLAR VE FATHERPRO İLK10 HAVUZU (MALİBABA DAHİL) ---
    tum_birlesik = _gs_tum_sinyalleri_birlestir(
        ana_df, ek_df, dk_results, td_sonuclar, rsi_haritasi, tr_time, malibaba_df=malibaba_df
    )

    # Sembol bazli kesintisiz ilk tespit saati & fiyati (ORTAK ve TOP 5 icin)
    onceki_var = bool(prev_state)
    yeni_girenler = []
    for x in tum_birlesik:
        s = x["SEMBOL"]
        anahtar = f"ANY:{s}"
        yeni_mi = onceki_var and (anahtar not in prev_state)
        ilk_s, ilk_f = _ilk_tespit_coz(prev_state, new_state, anahtar, tr_time, _canli_veya(s, x["FIYAT"]))
        x["MUM"] = ilk_s
        x["FIYAT"] = ilk_f
        x["YENI_MI"] = yeni_mi
        x["SEKTOR"] = sektor_map.get(s, "")
        if yeni_mi:
            yeni_girenler.append(s)
        f15 = fiyat_15m_map.get(s)
        if f15:
            x["FIYAT_15M"] = f15["fiyat"]
            x["SAAT_15M"] = f15["saat"]
            x["GUNLUK_PCT"] = f15["gunluk_pct"]
        else:
            x["FIYAT_15M"] = ilk_f
            x["SAAT_15M"] = ""
            x["GUNLUK_PCT"] = None

    # Bir onceki taramada aktif olup bu taramada sartlari bozularak dusenler (+ hangi panelden dustugu)
    onceki_semboller = {k.split(":", 1)[1] for k in prev_state.keys() if k.startswith("ANY:")}
    simdiki_semboller = {x["SEMBOL"] for x in tum_birlesik}
    taramadan_dusenler = sorted(onceki_semboller - simdiki_semboller) if onceki_var else []
    dusen_panel_harita = {}
    panel_etiket_map = [
        ("ANA:", "Dip/EMA"),
        ("DK_1S:", "Düşen 1S"),
        ("DK_4S:", "Düşen 4S"),
        ("DK_GÜNLÜK:", "Düşen 1G"),
        ("DK_HAFTALIK:", "Düşen 1H"),
        ("TD_1G:", "TD 1G"),
        ("TD_1H:", "TD 1H"),
        ("KARMA:", "Karma"),
        ("MALIBABA:", "MALİBABA"),
    ]
    for sym_d in taramadan_dusenler:
        p_adlar = [lbl for pref, lbl in panel_etiket_map if f"{pref}{sym_d}" in prev_state]
        if p_adlar:
            dusen_panel_harita[sym_d] = ", ".join(p_adlar[:2]) + ("+" if len(p_adlar) > 2 else "")
    yeni_girenler = sorted(set(yeni_girenler))

    # Sicak sektorler (taramada en cok sinyal ureten ilk 6 sektor + sektor ort. XU100 RS)
    sektor_sayac = Counter(x["SEKTOR"] for x in tum_birlesik if x.get("SEKTOR"))
    sicak_sektorler = sektor_sayac.most_common(6)
    sektor_rs_map = {}
    for sek_ad, _ in sicak_sektorler:
        rs_degerler = [
            float(mv["rs_fark"])
            for sym_k, mv in skor_verisi_haritasi.items()
            if sektor_map.get(sym_k) == sek_ad and isinstance(mv.get("rs_fark"), (int, float)) and np.isfinite(mv["rs_fark"])
        ]
        if rs_degerler:
            sektor_rs_map[sek_ad] = round(sum(rs_degerler) / len(rs_degerler), 1)

    print(f"   [STATE] Onceki hafiza: {len(prev_state)} kayit | Korunan aktif tespit: {korunan_sayac} | Yeni giren: {len(yeni_girenler)} | Dusen: {len(taramadan_dusenler)} | Aktif: {len(new_state)}")

    birlesik_map = {x["SEMBOL"]: x for x in tum_birlesik}
    malibaba_sym_set = set(malibaba_df["SEMBOL"].astype(str).str.upper()) if not malibaba_df.empty else set()
    # Histerezis icin onceki kosuda ILK10 ALIM HAZIR olan semboller
    prev_i10_hazir = {
        k.split(":", 1)[1]
        for k, v in (prev_tg_state or {}).items()
        if k.startswith("TG_ILK10:") and isinstance(v, dict) and v.get("aktif") and v.get("durum") == "HAZIR"
    }
    analiz_cache = {}
    ilk10_list, veto_ozet, veto_adaylar, pusu_pullback, pusu_r1 = akilli_top5_sec(
        tum_birlesik,
        skor_verisi_haritasi,
        df_1d_cache,
        fiyat_15m_map,
        xu100_info,
        kapanis_modu=kapanis_modu,
        malibaba_set=malibaba_sym_set,
        analiz_cache_out=analiz_cache,
        tv_fiyat_map=tv_fiyat_map,
        prev_i10_hazir=prev_i10_hazir,
    )
    ilk10_hazir_cnt = sum(1 for x in ilk10_list if x.get("DURUM_KOD") == "HAZIR")
    ilk10_izle_cnt = len(ilk10_list) - ilk10_hazir_cnt

    # Pusu tetiklenme kontrolu (onceki kosuda PUSU_R1 veya PUSU_PB'de bekleyen hisse tetigi gecti mi?)
    # Ayni gun icinde TG_PUSU:* kilidi olan hisseler tekrar Telegram uyarisi atmaz (whipsaw spam korumasi)
    force_tg_main = os.environ.get("FORCE_TG", "").strip().lower() in ("1", "true", "yes")
    tatil_sessiz = _bist_tatil_mi(simdi_ist.date()) and not force_tg_main
    bugun_tg_str = son_islem_gunu.strftime("%d.%m.%Y") if son_islem_gunu is not None else simdi_ist.strftime("%d.%m.%Y")
    onceki_tg_gun = prev_tg_state.get("TG_TARIH", {}).get("saat", "") if isinstance(prev_tg_state.get("TG_TARIH"), dict) else ""
    pusu_bildirilen_bugun = {
        k.split(":", 1)[1]
        for k in (prev_tg_state or {}).keys()
        if k.startswith("TG_PUSU:") and (onceki_tg_gun == bugun_tg_str)
    }

    def _pusu_guncel_fiyat(sym_p: str) -> float:
        f_p = _canli_veya(sym_p, 0.0)
        if f_p > 0:
            return f_p
        tv_p = tv_fiyat_map.get(sym_p) if isinstance(tv_fiyat_map, dict) else None
        if tv_p and isinstance(tv_p.get("fiyat"), (int, float)) and tv_p["fiyat"] > 0:
            return float(tv_p["fiyat"])
        df_p = df_1d_cache.get(sym_p) if isinstance(df_1d_cache, dict) else None
        if df_p is not None and not df_p.empty:
            v_p = float(df_p["Close"].iloc[-1])
            if np.isfinite(v_p) and v_p > 0:
                return v_p
        return 0.0

    pusu_events = []
    pusu_tetik_anahtarlar = []
    triggered_pusu_keys = set()
    if not tatil_sessiz:
        for pk_k, pk_v in (prev_state or {}).items():
            if not isinstance(pk_v, dict):
                continue
            if pk_k.startswith("PUSU_R1:"):
                s_p = pk_k.split(":", 1)[1]
                if s_p in bolunme_suphe_set:
                    continue
                r1_trig = float(pk_v.get("fiyat", 0.0) or 0.0)
                f_now_p = _pusu_guncel_fiyat(s_p)
                if r1_trig > 0 and f_now_p >= r1_trig * 1.003:
                    triggered_pusu_keys.add(pk_k)
                    if pk_k not in pusu_bildirilen_bugun:
                        pusu_events.append(f"⚡ <b>PUSU TETİKLENDİ (R1 Kırılımı):</b> <b>{_tg_html_temizle(s_p)}</b> {r1_trig:.2f} ₺ üstüne çıktı ({f_now_p:.2f} ₺)")
                        pusu_tetik_anahtarlar.append(pk_k)
            elif pk_k.startswith("PUSU_PB:"):
                s_p = pk_k.split(":", 1)[1]
                if s_p in bolunme_suphe_set:
                    continue
                pb_ust = float(pk_v.get("fiyat", 0.0) or 0.0)
                pb_alt = float(pk_v.get("alt", 0.0) or 0.0)
                pb_stp = float(pk_v.get("stop", 0.0) or 0.0)
                f_now_p = _pusu_guncel_fiyat(s_p)
                f15_p = fiyat_15m_map.get(s_p) if isinstance(fiyat_15m_map, dict) else None
                gp_p_v = f15_p.get("gunluk_pct") if f15_p else ((tv_fiyat_map.get(s_p) or {}).get("gunluk_pct") if isinstance(tv_fiyat_map, dict) else None)
                sert_dusuk_p = isinstance(gp_p_v, (int, float)) and np.isfinite(gp_p_v) and float(gp_p_v) <= -5.0
                alt_taban_p = max(pb_ust * 0.94, pb_alt * 0.99 if pb_alt > 0 else 0.0, pb_stp * 1.005 if pb_stp > 0 else 0.0)
                if (not sert_dusuk_p) and pb_ust > 0 and alt_taban_p < f_now_p <= pb_ust * 1.005:
                    triggered_pusu_keys.add(pk_k)
                    if pk_k not in pusu_bildirilen_bugun:
                        pusu_events.append(f"🎯 <b>PUSU TETİKLENDİ (Pullback Bandı):</b> <b>{_tg_html_temizle(s_p)}</b> alım bandına çekildi ({f_now_p:.2f} ₺ ≤ {pb_ust:.2f} ₺)")
                        pusu_tetik_anahtarlar.append(pk_k)
    for pb_it in pusu_pullback:
        pb_k = f"PUSU_PB:{pb_it['SEMBOL']}"
        if pb_k not in triggered_pusu_keys and pb_k not in pusu_bildirilen_bugun:
            new_state[pb_k] = {
                "saat": tr_time,
                "fiyat": round(float(pb_it["ALIM_UST"]), 2),
                "alt": round(float(pb_it["ALIM_ALT"]), 2),
                "stop": round(float(pb_it["STOP_FIYAT"]), 2),
            }
    for r1_it in pusu_r1:
        r1_lv_p = (r1_it.get("SR") or {}).get("r1")
        r1_k = f"PUSU_R1:{r1_it['SEMBOL']}"
        if r1_k not in triggered_pusu_keys and r1_k not in pusu_bildirilen_bugun and isinstance(r1_lv_p, dict) and r1_lv_p.get("fiyat"):
            new_state[r1_k] = {"saat": tr_time, "fiyat": round(float(r1_lv_p["fiyat"]), 2)}

    pusu_tetik_bugun_set = set(pusu_bildirilen_bugun) | set(triggered_pusu_keys)

    # Telegram-only İLK10 Seviye Takibi (Hedef / R1 Kırılımı / Stop — sitede sıfır yer kaplar)
    def _ilk10_tg_seviye_takip():
        bugun_d = son_islem_gunu if son_islem_gunu is not None else simdi_ist.date()
        bugun_s = bugun_d.strftime("%d.%m.%Y")
        ilk10_sym_now = {x["SEMBOL"] for x in ilk10_list}
        mevcut = {
            k: dict(v)
            for k, v in (prev_tg_state or {}).items()
            if k.startswith("TG_TAKIP:") and isinstance(v, dict)
        }
        olaylar = []
        kapali_r1_map = {}
        if not tatil_sessiz:
            for tk_k in list(mevcut.keys()):
                rec = mevcut[tk_k]
                sym_t = tk_k.split(":", 1)[1]
                giris_s = str(rec.get("tarih", bugun_s))
                try:
                    giris_d = datetime.strptime(giris_s, "%d.%m.%Y").date()
                except Exception:
                    giris_d = bugun_d
                yas_gun = (bugun_d - giris_d).days
                is_hazir_rec = str(rec.get("durum", "HAZIR")) == "HAZIR"
                # HAZIR kayitlar 10 gun; IZLEME kayitlar en fazla 2 gun (ve listeden dustuyse ertesi gun temizlenir)
                izleme_suresi_doldu = (not is_hazir_rec) and (yas_gun > 2 or (yas_gun >= 1 and sym_t not in ilk10_sym_now))
                if yas_gun > 10 or izleme_suresi_doldu or (rec.get("kapandi") and yas_gun >= 1):
                    if rec.get("r1_ok") and rec.get("r1"):
                        kapali_r1_map[sym_t] = float(rec.get("r1", 0.0) or 0.0)
                    del mevcut[tk_k]
                    continue
                if rec.get("kapandi") or sym_t in bolunme_suphe_set:
                    continue

                f_cur = _pusu_guncel_fiyat(sym_t)
                if f_cur <= 0:
                    continue
                hi_b = f_cur
                lo_b = f_cur
                df_t = df_1d_cache.get(sym_t) if isinstance(df_1d_cache, dict) else None
                if df_t is not None and not df_t.empty and df_t.index[-1].date() > giris_d:
                    sh = float(df_t["High"].iloc[-1])
                    sl = float(df_t["Low"].iloc[-1])
                    if np.isfinite(sh) and sh > 0:
                        hi_b = max(hi_b, sh)
                    if np.isfinite(sl) and sl > 0:
                        lo_b = min(lo_b, sl)

                ep = float(rec.get("fiyat", 0.0) or 0.0)
                hd = float(rec.get("hedef", 0.0) or 0.0)
                sp = float(rec.get("stop", 0.0) or 0.0)
                r1 = float(rec.get("r1", 0.0) or 0.0)
                is_hazir = str(rec.get("durum", "HAZIR")) == "HAZIR"
                sym_t_esc = _tg_html_temizle(sym_t)

                if is_hazir and sp > 0 and (not rec.get("sp_ok")) and (lo_b <= sp or f_cur <= sp):
                    pct = ((sp / ep - 1.0) * 100.0) if ep > 0 else 0.0
                    rec["sp_ok"] = True
                    rec["kapandi"] = True
                    olaylar.append(f"🛑 <b>{sym_t_esc}</b> STOP kırıldı ({sp:.2f} ₺ · {pct:+.1f}% · Giriş {ep:.2f})")
                elif is_hazir and hd > ep > 0 and (not rec.get("hd_ok")) and (hi_b >= hd or f_cur >= hd):
                    pct = (hd / ep - 1.0) * 100.0
                    rec["hd_ok"] = True
                    rec["kapandi"] = True
                    olaylar.append(f"🎯 <b>{sym_t_esc}</b> HEDEFE ULAŞTI ({hd:.2f} ₺ · {pct:+.1f}% · Giriş {ep:.2f})")
                elif (
                    r1 > 0
                    and (not rec.get("r1_ok"))
                    and (not is_hazir or hd <= 0 or r1 < hd * 0.99)
                    and (hi_b >= r1 * 1.003 or f_cur >= r1 * 1.003)
                ):
                    pct = ((f_cur / ep - 1.0) * 100.0) if ep > 0 else 0.0
                    rec["r1_ok"] = True
                    if not is_hazir:
                        rec["kapandi"] = True
                    olaylar.append(f"🧱 <b>{sym_t_esc}</b> R1 KIRILDI ({r1:.2f} ₺ · Güncel {f_cur:.2f} ₺ · {pct:+.1f}%)")

            for it_t in ilk10_list:
                s_t = it_t["SEMBOL"]
                if s_t in bolunme_suphe_set:
                    continue
                tk_k = f"TG_TAKIP:{s_t}"
                dur_t = str(it_t.get("DURUM_KOD", "IZLEME"))
                vnot_t = str(it_t.get("VETO_NOT", ""))
                # IZLEME tarafinda yalnizca gercek 'R1 Kirilimi Bekle' adaylarini takip et (dusuk skorlu churn spamini onle)
                if dur_t != "HAZIR" and "R1 Kırılımı Bekle" not in vnot_t:
                    continue
                sr_t = it_t.get("SR") or {}
                r1_v = float(sr_t["r1"]["fiyat"]) if (isinstance(sr_t.get("r1"), dict) and sr_t["r1"].get("fiyat")) else 0.0
                f_now_t = float(it_t["FIYAT"])
                r1_zaten_ok = bool(
                    r1_v > 0 and (
                        f_now_t >= r1_v * 1.003
                        or (s_t in kapali_r1_map and kapali_r1_map[s_t] > 0 and abs(r1_v - kapali_r1_map[s_t]) / r1_v <= 0.01)
                    )
                )
                if tk_k not in mevcut:
                    mevcut[tk_k] = {
                        "tarih": bugun_s,
                        "fiyat": round(f_now_t, 2),
                        "hedef": round(float(it_t["HEDEF_FIYAT"]), 2),
                        "stop": round(float(it_t["STOP_FIYAT"]), 2),
                        "r1": round(r1_v, 2),
                        "durum": dur_t,
                        "r1_ok": r1_zaten_ok,
                        "hd_ok": False,
                        "sp_ok": False,
                        "kapandi": False,
                    }
                elif dur_t == "HAZIR" and mevcut[tk_k].get("durum") != "HAZIR":
                    # IZLEME -> HAZIR yukselirse yeni giris/stop/hedef ile takibi guncelle (eski r1_ok yalnizca ayni R1 ise tasinir)
                    old_r1_v = float(mevcut[tk_k].get("r1", 0.0) or 0.0)
                    ayni_r1 = bool(old_r1_v > 0 and r1_v > 0 and abs(r1_v - old_r1_v) / r1_v <= 0.01)
                    mevcut[tk_k] = {
                        "tarih": bugun_s,
                        "fiyat": round(f_now_t, 2),
                        "hedef": round(float(it_t["HEDEF_FIYAT"]), 2),
                        "stop": round(float(it_t["STOP_FIYAT"]), 2),
                        "r1": round(r1_v, 2),
                        "durum": "HAZIR",
                        "r1_ok": r1_zaten_ok or (ayni_r1 and bool(mevcut[tk_k].get("r1_ok"))),
                        "hd_ok": False,
                        "sp_ok": False,
                        "kapandi": False,
                    }
        return mevcut, olaylar

    takip_state_map, level_events = _ilk10_tg_seviye_takip()

    # Once analiz.json uret, ardindan canli HTML panelini yaz
    os.makedirs("_site", exist_ok=True)
    try:
        analiz_n = tum_bist_analiz_json_olustur(
            bist_hisseler=bist_hisseler,
            birlesik_map=birlesik_map,
            ilk10_list=ilk10_list,
            analiz_cache=analiz_cache,
            skor_verisi=skor_verisi_haritasi,
            df_1d_cache=df_1d_cache,
            df_4h_elenen_cache=df_4h_elenen_cache,
            global_filtre_not=global_filtre_not,
            sektor_map=sektor_map,
            fiyat_15m_map=fiyat_15m_map,
            tv_fiyat_map=tv_fiyat_map,
            xu100_info=xu100_info,
            xu100_20b=xu100_20b,
            malibaba_set=malibaba_sym_set,
            kapanis_modu=kapanis_modu,
            tr_time=tr_time,
            yol="_site/analiz.json",
        )
        print(f"   [RONTGEN] _site/analiz.json hazir: {analiz_n}/{len(bist_hisseler)} BIST hissesi analiz edildi | Pusu PB:{len(pusu_pullback)} R1:{len(pusu_r1)}.")
    except Exception as e:
        print(f"   [RONTGEN UYARI] analiz.json olusturulamadi (panel korundu): {e}")

    # --- HTML OLUŞTUR ---
    html_icerik = build_full_html(
        ana_df=ana_df, ek_df=ek_df, dk_results=dk_results, dk_multi=dk_multi,
        td_sonuclar=td_sonuclar, ilk10_list=ilk10_list,
        veto_ozet=veto_ozet, veto_adaylar=veto_adaylar, xu100_info=xu100_info,
        breadth=breadth, sicak_sektorler=sicak_sektorler, sektor_map=sektor_map,
        yeni_girenler=yeni_girenler, taramadan_dusenler=taramadan_dusenler,
        fiyat_15m_map=fiyat_15m_map,
        td_ok_1d=td_ok_1d, td_ok_1w=td_ok_1w,
        tamamlanan_gun=tamamlanan_gun, toplam_hisse=len(bist_hisseler),
        elenen_aylik_30=elenen_aylik_30, elenen_likidite=elenen_likidite,
        tr_time=tr_time, gecen_sure=gecen_sure, xu100_20b=xu100_20b,
        xu100_fiyat=xu100_fiyat, xu100_gunluk=xu100_gunluk,
        seans_durum=seans_durum, kaynak_kod=kaynak_kod, kapsama=kapsama,
        hafta_ici_gecici=hafta_ici_gecici,
        sektor_rs_map=sektor_rs_map,
        dusen_panel_harita=dusen_panel_harita,
        malibaba_df=malibaba_df,
        pusu_pullback=pusu_pullback,
        pusu_r1=pusu_r1,
        tv_fiyat_map=tv_fiyat_map,
        pusu_tetik_bugun_set=pusu_tetik_bugun_set,
    )

    with open("_site/index.html", "w", encoding="utf-8") as f:
        f.write(html_icerik)

    # Kismi veri kesintisi korumasi: evrenin %70'inden azi yuklendiyse veya SABIT_55'e dusulduyse state/TG kirletme
    kismi_veri_kesintisi = (kaynak_kod == "SABIT_55") or (ok_1d_sayac < max(50, int(len(bist_hisseler) * 0.70)))
    if kismi_veri_kesintisi:
        print(f"[KORUMA] Kismi veri kesintisi ({kaynak_kod}, 1G={ok_1d_sayac}/{len(bist_hisseler)}) — state.json ve Telegram korundu.")
        new_state = dict(prev_state)
        new_tg_state.clear()
        new_tg_state.update(prev_tg_state)
    else:
        # --- TELEGRAM ANLIK BİLDİRİM BOTU (FATHERPRO İLK10 + PUSU TETİK) ---
        tg_teslim_ok = True
        try:
            tg_teslim_ok = bool(telegram_bildirim_gonder(
                ilk10_list=ilk10_list,
                xu100_info=xu100_info,
                breadth=breadth,
                prev_tg_state=prev_tg_state,
                new_tg_state=new_tg_state,
                tr_time=tr_time,
                simdi_ist=simdi_ist,
                son_islem_gunu=son_islem_gunu,
                pusu_events=pusu_events,
                pusu_tetik_anahtarlar=pusu_tetik_anahtarlar,
                level_events=level_events,
                takip_state_map=takip_state_map,
            ))
        except Exception as e:
            tg_teslim_ok = False
            new_tg_state.clear()
            new_tg_state.update(prev_tg_state)
            print(f"[TG] Beklenmeyen hata (site ve state korundu): {e}")

        if not tg_teslim_ok and triggered_pusu_keys:
            for _pk in triggered_pusu_keys:
                if _pk in (prev_state or {}):
                    new_state[_pk] = prev_state[_pk]

    durum_dosyasi_kaydet(new_state, tr_time, "_site/state.json", tg_state=new_tg_state)
    durum_dosyasi_kaydet(new_state, tr_time, "state.json", tg_state=new_tg_state)

    # --- GOOGLE E-TABLOLAR OTOMATİK AKTARIM (YALNIZCA 18:27 RESMİ KAPANIŞTA · KESİNTİ KORUMALI) ---
    force_gs_main = os.environ.get("FORCE_GSHEET", "").strip().lower() in ("1", "true", "yes")
    if kismi_veri_kesintisi and not force_gs_main:
        print(f"[KORUMA] Kismi veri kesintisi ({kaynak_kod}, 1G={ok_1d_sayac}/{len(bist_hisseler)}) — Google Sheets aktarimi atlandi.")
    else:
        google_sheets_aktar(
            ana_df=ana_df,
            ek_df=ek_df,
            dk_results=dk_results,
            td_sonuclar=td_sonuclar,
            ilk10_list=ilk10_list,
            rsi_haritasi=rsi_haritasi,
            tr_time=tr_time,
            simdi_ist=simdi_ist,
            son_islem_gunu=son_islem_gunu,
            malibaba_df=malibaba_df,
        )

    print(
        f"TAMAMLANDI ({gecen_sure:.1f} sn) | 1A >%{MAKS_AYLIK_GETIRI_YUZDE:g} Elenen: {elenen_aylik_30} | Sig (<5M) Elenen: {elenen_likidite} | Bolunme Suphe: {elenen_bolunme} | "
        f"Ana: {len(ana_df)} | Dusen Kirilim: {sum(len(v) for v in dk_results.values())} | "
        f"TD (1G+1H): {len(td_sonuclar)} | Karma: {len(ek_df)} | MALİBABA: {len(malibaba_df)} | "
        f"FATHERPRO İLK10: {len(ilk10_list)} (Hazir:{ilk10_hazir_cnt} / Izleme:{ilk10_izle_cnt}) "
        f"(Veto L:{veto_ozet['likidite']} U:{veto_ozet['uzaklik']} D:{veto_ozet['direnc']} T:{veto_ozet['tavan']} St:{veto_ozet.get('satis', 0)} Tr:{veto_ozet['trend']} E:{veto_ozet['endeks']} S:{veto_ozet['skor']})"
    )


def _pro_v5_tek_hisse_analiz(
    sym: str,
    it: dict,
    m: dict,
    df_d: pd.DataFrame,
    fiyat_15m_map: dict,
    xu100_info: dict,
    kapanis_modu: bool = False,
    mb_set: set = None,
    tv_fiyat_map: dict = None,
    onceki_hazir: bool = False,
):
    """Tek bir hisse icin tam PRO v5 3-sutunlu skor, veto, destek/direnc ve islem planini hesaplar."""
    if not m or df_d is None or len(df_d) < 40:
        return None
    mb_set = mb_set if isinstance(mb_set, set) else set()
    endeks_zayif = xu100_info.get("rejim_kod") == "ZAYIF"
    xu100_20g_1d = float(xu100_info.get("getiri_20g_1d", 0.0))

    c4, pc4, op4 = m["close"], m["prev_close"], m["open"]
    e34_4, pe34_4 = m["ema34"], m["prev_ema34"]
    t3_4, pt3_4, p2t3_4 = m["t3"], m["prev_t3"], m["prev2_t3"]
    st4_val, st4_dir, prev_st4_dir = m["st_val"], m["st_dir"], m["prev_st_dir"]
    macd_4, sig_4, hist_4, phist_4 = m["macd"], m["macd_sig"], m["macd_hist"], m["prev_macd_hist"]
    rsi_4, rsi_ema_4 = m["rsi"], m["rsi_ema"]
    prev_rsi_4 = m.get("prev_rsi", rsi_4)
    is_fb_1g = bool(m.get("is_fallback_1g", False))
    hx = m["hacim_orani"]
    prev_hx = m.get("prev_hacim_orani", hx)
    htl = m["hacim_tl_m"]
    prev_htl = m.get("prev_hacim_tl_m", htl)
    htl_eff = htl if kapanis_modu else max(htl, prev_htl)
    rs, kg = m["rs_fark"], m["kapanis_gucu"]
    div4_var, div4_txt = m["div_var"], m["div_metin"]

    if not all(np.isfinite(v) for v in [c4, pc4, op4, e34_4, pe34_4, t3_4, pt3_4, p2t3_4, rsi_4]) or c4 <= 0:
        return None

    for _tek_pass in (0,):
        # --- VETO 1: LİKİDİTE (SIĞ TAHTA KİLİDİ · 20G MEDYAN CİRO >= 15M TL) ---
        # Erken veto edilse bile asagida tam 3 sutunlu PRO v5 skoru + kirilimi hesaplanip gosterilir
        erken_veto = None  # (veto_sayac_anahtari, sebep)
        d_ciro_m = 0.0
        d_medyan_ciro_m = 0.0
        if "Volume" in df_d.columns and not df_d.empty:
            v_d_son = float(df_d["Volume"].iloc[-1])
            c_d_son = float(df_d["Close"].iloc[-1])
            if np.isfinite(v_d_son) and np.isfinite(c_d_son):
                d_ciro_m = (c_d_son * v_d_son) / 1_000_000.0
            dilim_20 = df_d.iloc[-20:] if (kapanis_modu or len(df_d) < 21) else df_d.iloc[-21:-1]
            ciro_ser = (dilim_20["Close"] * dilim_20["Volume"]).replace([np.inf, -np.inf], np.nan).dropna() / 1_000_000.0
            if not ciro_ser.empty:
                d_medyan_ciro_m = float(ciro_ser.median())
        likidite_ref_m = max(htl_eff, d_ciro_m / 2.0) if kapanis_modu else htl_eff
        yari_sig_uyari = False
        if d_medyan_ciro_m < 12.0:
            erken_veto = ("likidite", f"💧 Sığ Tahta (20G Medyan {d_medyan_ciro_m:.1f}M ₺ < 12M)")
        elif likidite_ref_m < 5.0:
            erken_veto = ("likidite", f"💧 Bugünkü Ciro Düşük ({likidite_ref_m:.1f}M ₺ < 5M)")
        elif d_medyan_ciro_m < ILK10_MIN_MEDYAN_CIRO_M:
            yari_sig_uyari = True

        tarama_fiyati = round(float(it["FIYAT"]), 2)
        f15 = fiyat_15m_map.get(sym) if isinstance(fiyat_15m_map, dict) else None
        if (not f15) and isinstance(tv_fiyat_map, dict):
            f15 = tv_fiyat_map.get(sym)
        fiyat_canli = round(float(f15["fiyat"]), 2) if (f15 and f15.get("fiyat")) else tarama_fiyati
        saat_15m = f15.get("saat", "") if f15 else ""
        gunluk_pct = f15.get("gunluk_pct") if f15 else None
        if gunluk_pct is None and len(df_d) >= 2:
            _last_c = float(df_d["Close"].iloc[-1])
            _prev_c = float(df_d["Close"].iloc[-2])
            if np.isfinite(_last_c) and np.isfinite(_prev_c) and _prev_c > 0:
                gunluk_pct = round((_last_c / _prev_c - 1.0) * 100.0, 2)

        # --- VETO 2B: TAVAN / GÜNLÜK AŞIRI PRİM (> +%5.5) & SERT SATIŞ (≤ -%5.0) KORUMASI ---
        if erken_veto is None and isinstance(gunluk_pct, (int, float)) and np.isfinite(gunluk_pct):
            if gunluk_pct >= 9.0:
                erken_veto = ("tavan", f"🔒 Tavan Kilidi (+%{gunluk_pct:.1f})")
            elif gunluk_pct > ILK10_MAX_GUNLUK_PRIM:
                erken_veto = ("tavan", f"🔥 Günlük Aşırı Prim (+%{gunluk_pct:.1f} > +%{ILK10_MAX_GUNLUK_PRIM:g})")
            elif gunluk_pct <= -5.0:
                erken_veto = ("satis", f"🔻 Sert Satış ({gunluk_pct:+.1f}%)")

        # --- GÜNLÜK (1G) ANALİZ ---
        d = df_d.copy()
        d["EMA34"] = hesapla_ema(d["Close"], 34)
        d["EMA55"] = hesapla_ema(d["Close"], 55)
        d["EMA200"] = hesapla_ema(d["Close"], 200)
        d["T3"] = hesapla_tillson_t3(d, 5, 0.7)
        d["RSI14"] = hesapla_rsi_wilder(d["Close"], 14)
        d_st_val, d_st_dir = hesapla_supertrend(d, period=10, multiplier=3.0)
        d_macd, d_sig, d_hist = hesapla_macd(d["Close"])
        d_atr = hesapla_atr_wilder(d, 14)
        d_adx, d_pdi, d_mdi = hesapla_adx_wilder(d, 14)

        cd = float(d["Close"].iloc[-1])
        op_d = float(d["Open"].iloc[-1])
        rs_4s = float(rs)
        rs_4s_cap = max(-10.0, min(10.0, rs_4s))
        rs_1d = rs_4s_cap
        if len(d) >= 21:
            c_20_1d = float(d["Close"].iloc[-21])
            if np.isfinite(c_20_1d) and c_20_1d > 0:
                rs_1d = round(((cd / c_20_1d - 1.0) * 100.0) - xu100_20g_1d, 2)
        rs = round(0.60 * rs_1d + 0.40 * rs_4s_cap, 2)
        e34_d = float(d["EMA34"].iloc[-1])
        e55_d = float(d["EMA55"].iloc[-1])
        e34_d_eski = float(d["EMA34"].iloc[-5]) if len(d) >= 6 else e34_d
        e200_d = float(d["EMA200"].iloc[-1]) if len(d) >= 150 else np.nan
        t3_d = float(d["T3"].iloc[-1])
        pt3_d = float(d["T3"].iloc[-2])
        std_val = float(d_st_val.iloc[-1])
        std_dir = int(d_st_dir.iloc[-1])
        atr_d = float(d_atr.iloc[-1])
        adx_d = float(d_adx.iloc[-1])
        adx_prev3 = float(d_adx.iloc[-4]) if len(d) >= 20 else adx_d
        pdi_d = float(d_pdi.iloc[-1])
        mdi_d = float(d_mdi.iloc[-1])
        macd_d_now, sig_d_now = float(d_macd.iloc[-1]), float(d_sig.iloc[-1])
        hist_d_now, hist_d_prev = float(d_hist.iloc[-1]), float(d_hist.iloc[-2])
        div1d_var, div1d_txt = _rsi_pozitif_uyumsuzluk_bul(d)
        kg_d = _mum_kapanis_gucu(d.iloc[-1])

        # --- VETO 2C: "GİTMİŞ HİSSE" / AŞIRI UZAKLAŞMA KİLİDİ (PULLBACK BEKLE) ---
        d_e34_uzak_pct = (fiyat_canli - e34_d) / e34_d * 100.0 if e34_d > 0 else 0.0
        d_e34_atr = (fiyat_canli - e34_d) / atr_d if (np.isfinite(atr_d) and atr_d > 0) else 0.0
        d_t3_uzak_pct = (fiyat_canli - t3_d) / t3_d * 100.0 if t3_d > 0 else 0.0
        c_5g_once = float(d["Close"].iloc[-6]) if len(d) >= 6 else cd
        getiri_5g = ((fiyat_canli / c_5g_once - 1.0) * 100.0) if c_5g_once > 0 else 0.0

        uzak_nedenler = []
        t3_hizli_not = False
        if d_e34_uzak_pct > 6.5:
            uzak_nedenler.append(f"EMA34 +%{d_e34_uzak_pct:.1f}")
        if d_e34_atr > 2.2:
            uzak_nedenler.append(f"{d_e34_atr:.1f} ATR")
        if d_t3_uzak_pct > 8.0 or (d_t3_uzak_pct > 5.5 and (d_e34_uzak_pct > 4.5 or d_e34_atr > 1.5)):
            uzak_nedenler.append(f"T3 +%{d_t3_uzak_pct:.1f}")
        elif d_t3_uzak_pct > 5.5:
            # EMA34 <= %4.5 ve <= 1.5 ATR iken T3(5) hizli kopusu sert veto olmaz, kademeli giris notu olarak uyarilir
            t3_hizli_not = True
        if getiri_5g > 14.0:
            uzak_nedenler.append(f"5G +%{getiri_5g:.1f}")

        if erken_veto is None and uzak_nedenler:
            erken_veto = ("uzaklik", f"⏳ Gitmiş / Pullback Bekle ({' · '.join(uzak_nedenler[:2])})")

        # --- MAJÖR PUSULA (proFATHER v2: 55G Donchian Orta Çizgi) & 52H BANT ---
        mp_dilim = d.iloc[-55:] if len(d) >= 55 else d
        mp_h55 = float(np.nanmax(mp_dilim["High"].values.astype(float)))
        mp_l55 = float(np.nanmin(mp_dilim["Low"].values.astype(float)))
        major_pusula = round((mp_h55 + mp_l55) / 2.0, 2) if (np.isfinite(mp_h55) and np.isfinite(mp_l55) and mp_h55 > 0) else np.nan

        dilim_52h = d.iloc[-252:] if len(d) >= 252 else d
        h52_val = float(np.nanmax(dilim_52h["High"].values.astype(float))) if not dilim_52h.empty else np.nan
        l52_val = float(np.nanmin(dilim_52h["Low"].values.astype(float))) if not dilim_52h.empty else np.nan

        # Destek / Direnc motoru (yapisal stop ve R1/R2 hedefleri icin once hesaplanir)
        sr_top5 = hesapla_destek_direnc(
            d,
            fiyat_canli,
            atr_d=atr_d,
            extra_levels=[
                (e34_d, "EMA34", 2.4),
                (e55_d, "EMA55", 1.8),
                (e200_d, "EMA200", 2.8),
                (std_val, "ST", 2.2),
                (major_pusula, "Majör Pusula", 2.6),
            ],
        )

        # --- HAFTALIK (1H) ANALİZ (Ana trend ve hedef kademesi icin once hesaplanir) ---
        df_w = d[["Open", "High", "Low", "Close"]].resample("W-FRI").agg({
            "Open": "first", "High": "max", "Low": "min", "Close": "last",
        }).dropna()
        w_t3_yesil = False
        w_t3_ustunde = False
        w_t3_val = np.nan
        w_e34_val = np.nan
        w_durum = "VERİ AZ"
        if len(df_w) >= 15:
            w_t3_ser = hesapla_tillson_t3(df_w, 5, 0.7)
            w_c = float(df_w["Close"].iloc[-1])
            w_t3_val = float(w_t3_ser.iloc[-1])
            w_pt3 = float(w_t3_ser.iloc[-2])
            if np.isfinite(w_t3_val) and np.isfinite(w_pt3):
                w_t3_yesil = w_t3_val > w_pt3
                w_t3_ustunde = w_c > w_t3_val
                w_durum = "T3 AL ✓" if (w_t3_yesil and w_t3_ustunde) else ("DÖNÜŞTE" if (w_t3_yesil or w_t3_ustunde) else "T3 SAT ✗")
        if len(df_w) >= 35:
            _we34_ser = hesapla_ema(df_w["Close"].astype(float), 34)
            _we34_last = float(_we34_ser.iloc[-1])
            if np.isfinite(_we34_last) and _we34_last > 0:
                w_e34_val = _we34_last

        # 60 Günlük Ana Direnç, EMA200 Duvarı & Yapısal Stop / Kademeli Hedef (T1/T2) / R:R
        st4_al = st4_dir == 1
        st4_yeni_al = (st4_dir == 1) and (prev_st4_dir == -1)
        std_al = std_dir == 1
        d_e200_ok_pre = bool(np.isfinite(e200_d) and (fiyat_canli > e200_d))
        ana_trend_guclu = bool(d_e200_ok_pre and w_t3_yesil and w_t3_ustunde)

        atr_safe = float(atr_d) if (np.isfinite(atr_d) and atr_d > 0) else (fiyat_canli * 0.025)
        min_stop_dist = min(fiyat_canli * 0.045, max(0.80 * atr_safe, fiyat_canli * 0.020))
        max_stop_dist = min(fiyat_canli * 0.10, max(2.2 * atr_safe, fiyat_canli * 0.065))

        d1_ref = sr_top5.get("d1")
        d1_f = float(d1_ref["fiyat"]) if (isinstance(d1_ref, dict) and d1_ref.get("fiyat") is not None) else np.nan
        d1_mesafe_pct = ((fiyat_canli - d1_f) / fiyat_canli * 100.0) if (np.isfinite(d1_f) and 0 < d1_f < fiyat_canli) else 99.0

        # Yapısal Stop: D1 makul mesafedeyse (0.8%–6.5% veya <= 1.8 ATR, ama en fazla %8.5) stop D1'in 0.25 ATR altina yerlesir
        if np.isfinite(d1_f) and 0 < d1_f < fiyat_canli and d1_mesafe_pct <= 8.5 and (d1_mesafe_pct <= 6.5 or (fiyat_canli - d1_f) <= 1.8 * atr_safe):
            tampon = max(0.01, min(0.25 * atr_safe, d1_f * 0.015), d1_f * 0.006)
            stop_fiyat = d1_f - tampon
            if (fiyat_canli - stop_fiyat) < min_stop_dist:
                stop_fiyat = fiyat_canli - min_stop_dist
            if (fiyat_canli - stop_fiyat) > max_stop_dist:
                stop_fiyat = max(stop_fiyat, fiyat_canli - max_stop_dist)
        else:
            # D1 cok uzaksa (bosluk/tarihi dip): ATR bazli + son5_low tamponlu, min_stop_dist..max_stop_dist araliginda
            stop_atr = fiyat_canli - 1.5 * atr_safe
            son5_tampon = (m["son5_low"] - 0.20 * atr_safe) if (np.isfinite(m["son5_low"]) and m["son5_low"] > 0) else stop_atr
            stop_fiyat = max(stop_atr, min(son5_tampon, fiyat_canli - min_stop_dist))
            stop_fiyat = min(stop_fiyat, fiyat_canli - min_stop_dist)
            stop_fiyat = max(stop_fiyat, fiyat_canli - max_stop_dist)

        stop_fiyat = max(0.01, stop_fiyat)
        hedef_atr = fiyat_canli + 2.5 * atr_safe

        # Son 60 gün tepe direnci (bugün hariç son 60 gün)
        d_60 = d["High"].iloc[-61:-1] if len(d) >= 62 else d["High"].iloc[:-1]
        direnc_60g = float(d_60.max()) if not d_60.empty else 0.0
        direnc_mesafe_pct = ((direnc_60g - fiyat_canli) / fiyat_canli * 100.0) if (direnc_60g > fiyat_canli and fiyat_canli > 0) else 99.0

        r1_ref = sr_top5.get("r1")
        r2_ref = sr_top5.get("r2")
        r1_f = float(r1_ref["fiyat"]) if (isinstance(r1_ref, dict) and r1_ref.get("fiyat") is not None) else np.nan
        r2_f = float(r2_ref["fiyat"]) if (isinstance(r2_ref, dict) and r2_ref.get("fiyat") is not None) else np.nan
        r1_t1_ok = np.isfinite(r1_f) and r1_f >= fiyat_canli + max(0.70 * atr_safe, fiyat_canli * 0.020)
        breakout_esiginde = bool(ana_trend_guclu and 0.0 < direnc_mesafe_pct <= 2.5)

        # Kademeli Hedef (T1 ilk kar al, Hedef/T2 ana hedef — R1/R2 duvarlarina saygili)
        t1_fiyat = round(r1_f * 0.995, 2) if r1_t1_ok else None
        if breakout_esiginde:
            # Guclu ana trendde 60G zirve kirilim esiginde: hedefi 60G zirveye kilitleyip yapay 1.0R vetosu verme
            hedef_fiyat = min(hedef_atr, r2_f * 0.995) if (np.isfinite(r2_f) and r2_f > fiyat_canli * 1.03) else hedef_atr
        else:
            hedef_fiyat = min(hedef_atr, direnc_60g) if (direnc_60g > fiyat_canli) else hedef_atr
            if np.isfinite(r2_f) and r2_f > fiyat_canli * 1.015:
                hedef_fiyat = min(hedef_fiyat, r2_f * 0.995)
            # Zayif ana trendde (EMA200 alti veya 1H T3 SAT): yakin R1 duvarini atlayip R2'ye gitme, R1 onune sinirla
            if (not ana_trend_guclu) and np.isfinite(r1_f) and r1_f > fiyat_canli * 1.008:
                hedef_fiyat = min(hedef_fiyat, r1_f * 0.995)

        e200_duvar_pct = ((e200_d - fiyat_canli) / fiyat_canli * 100.0) if (np.isfinite(e200_d) and e200_d > fiyat_canli) else 99.0
        e200_duvar_yakin = 0.0 < e200_duvar_pct <= 3.0
        if e200_duvar_yakin:
            hedef_fiyat = min(hedef_fiyat, e200_d)

        stop_fiyat = round(stop_fiyat, 2)
        if fiyat_canli > 0.02 and stop_fiyat >= fiyat_canli:
            stop_fiyat = round(fiyat_canli - 0.01, 2)
        hedef_raw = hedef_fiyat
        hedef_fiyat = round(hedef_fiyat, 2)
        if hedef_raw > fiyat_canli and hedef_fiyat <= fiyat_canli:
            hedef_fiyat = round(fiyat_canli + 0.01, 2)
        if t1_fiyat is not None and (t1_fiyat >= hedef_fiyat * 0.985 or t1_fiyat <= fiyat_canli * 1.015):
            t1_fiyat = None
        stop_yuzde = (stop_fiyat - fiyat_canli) / fiyat_canli * 100.0 if fiyat_canli > 0 else 0.0
        hedef_yuzde = (hedef_fiyat - fiyat_canli) / fiyat_canli * 100.0 if fiyat_canli > 0 else 0.0
        raw_risk_tl = fiyat_canli - stop_fiyat
        risk_tl = raw_risk_tl if raw_risk_tl > 0.0 else 0.0
        risk_atr = (risk_tl / atr_d) if (risk_tl > 0 and np.isfinite(atr_d) and atr_d > 0) else 0.0
        rr_orani = round((hedef_fiyat - fiyat_canli) / risk_tl, 2) if risk_tl > 0 else 0.0

        # Iki kademeli R1: zayif ana trendde R1 kirilimi sonrasi R2'ye yeterli R:R (>=1.6R) varsa sert veto yerine IZLEME adayi
        hedef_r2_pot = min(hedef_atr, r2_f * 0.995) if (np.isfinite(r2_f) and r2_f > fiyat_canli * 1.015) else hedef_atr
        if direnc_60g > fiyat_canli:
            hedef_r2_pot = min(hedef_r2_pot, direnc_60g)
        # EMA200 zaten R1 duvariyla ayni/altindaysa R1 kirilimi EMA200'u de temizler; R2 potansiyelini kilitleme
        if e200_duvar_yakin and (not np.isfinite(r1_f) or e200_d > r1_f * 1.005):
            hedef_r2_pot = min(hedef_r2_pot, e200_d)
        rr_r2 = round((hedef_r2_pot - fiyat_canli) / risk_tl, 2) if risk_tl > 0 else 0.0
        r1_engeli_mi = bool((not ana_trend_guclu) and np.isfinite(r1_f) and r1_f > fiyat_canli * 1.008 and hedef_fiyat <= r1_f * 0.996 + 0.02)
        r1_izleme_aday = False

        # --- VETO 2: YAKIN 60G DUVAR DİRENCİ VEYA GENEL MİNİMUM R:R (< 1.35R) ---
        if erken_veto is None and (((not breakout_esiginde) and direnc_mesafe_pct < 2.0 and rr_orani < 1.5) or (rr_orani < 1.35)):
            if r1_engeli_mi and rr_r2 >= 1.6 and (breakout_esiginde or direnc_mesafe_pct >= 2.0):
                r1_izleme_aday = True
            else:
                v2_sebep = (
                    f"🧱 60G Direnç (+%{direnc_mesafe_pct:.1f} · {rr_orani:.1f}R)"
                    if ((not breakout_esiginde) and direnc_mesafe_pct < 2.0 and rr_orani < 1.5)
                    else f"⚖️ Düşük R:R ({rr_orani:.1f}R<1.35R)"
                )
                erken_veto = ("direnc", v2_sebep)

        # --- TAZELİK (BAR YAŞI), RETEST & VCP (VOLATİLİTE DARALMASI) ---
        above_e34_arr = (d["Close"].values > d["EMA34"].values)
        bars_above_e34 = 0
        for b_flag in reversed(above_e34_arr):
            if b_flag:
                bars_above_e34 += 1
            else:
                break

        st_arr = d_st_dir.values
        bars_st_al = 0
        for sv in reversed(st_arr):
            if sv == 1:
                bars_st_al += 1
            else:
                break

        son3_low_d = float(d["Low"].iloc[-3:].min())
        retest_var = (fiyat_canli > e34_d) and (
            (son3_low_d <= e34_d * 1.015) or (t3_d > 0 and son3_low_d <= t3_d * 1.015)
        )

        # VCP: Son 10 gunluk ATR < 30 gunluk ATR * 0.85 veya 4S sikisma
        atr_10 = float(hesapla_atr_wilder(d, 10).iloc[-1]) if len(d) >= 35 else np.nan
        atr_30 = float(hesapla_atr_wilder(d, 30).iloc[-1]) if len(d) >= 35 else np.nan
        vcp_var = (np.isfinite(atr_10) and np.isfinite(atr_30) and atr_30 > 0 and (atr_10 / atr_30) <= 0.85) or m.get("sqz_son5", False) or m.get("ema_sik_son3", False)

        # Günlük Akıllı Hacim & Akümülasyon Dengesi (Son 10 gün Yeşil vs Kırmızı Hacim)
        d_rvol = 0.0
        akumulasyon_ok = False
        if "Volume" in d.columns and len(d) >= 22:
            d_vol_sma = float(d["Volume"].iloc[-21:-1].mean())
            d_vol_son = float(d["Volume"].iloc[-1])
            d_vol_prev = float(d["Volume"].iloc[-2])
            if np.isfinite(d_vol_sma) and d_vol_sma > 0:
                d_rvol = round((d_vol_son / d_vol_sma) if kapanis_modu else (max(d_vol_son, d_vol_prev) / d_vol_sma), 2)
            son10 = d.iloc[-10:]
            yesil_v = son10[son10["Close"] >= son10["Open"]]["Volume"]
            kirmizi_v = son10[son10["Close"] < son10["Open"]]["Volume"]
            if len(yesil_v) >= 2 and len(kirmizi_v) >= 2:
                ym, km = float(yesil_v.mean()), float(kirmizi_v.mean())
                if np.isfinite(ym) and np.isfinite(km) and km > 0 and (ym / km) >= 1.25:
                    akumulasyon_ok = True
        hx_eff = max(hx, d_rvol) if kapanis_modu else max(hx, prev_hx, d_rvol)

        r1_info = sr_top5.get("r1")
        r1_pct = float(r1_info["pct"]) if (r1_info and isinstance(r1_info.get("pct"), (int, float))) else 99.0

        s_trend = 0
        s_giris = 0
        s_para = 0
        ceza = 0
        artilar = []
        uyarilar = []

        if r1_info and r1_pct <= 2.0:
            uyarilar.append(f"Yakın R1 direnci ({r1_info['fiyat']:.2f} · +{r1_pct:.1f}%)")
        if breakout_esiginde:
            uyarilar.append(f"60G Zirve kırılım eşiğinde ({direnc_60g:.2f} · +{direnc_mesafe_pct:.1f}%)")

        # === SÜTUN 1: TREND & YAPI (max 30 · sıfır bedava puan) ===
        d_e200_ok = np.isfinite(e200_d) and (fiyat_canli > e200_d)
        d_e200_tag = "EMA200✓" if d_e200_ok else ("EMA200✗" if np.isfinite(e200_d) else "")
        if w_t3_yesil and w_t3_ustunde:
            s_trend += 12
            artilar.append(f"Haftalık Tillson T3 AL'da ({w_t3_val:.2f})")
        elif w_t3_yesil or w_t3_ustunde:
            s_trend += 6
        elif w_durum == "T3 SAT ✗":
            uyarilar.append(f"Haftalık T3 ({w_t3_val:.2f}) SAT'ta")

        if d_e200_ok:
            s_trend += 8

        if is_fb_1g:
            if std_al:
                s_trend += 6
                st_durum = "1G Yedek AL ✓"
                artilar.append("Supertrend (10, 3) Günlükte AL'da (4S geçmişi kısa)")
            else:
                st_durum = "1G Yedek SAT ✗"
                uyarilar.append("Supertrend Günlükte SAT'ta (4S geçmişi kısa)")
        elif st4_al and std_al:
            s_trend += 10
            st_durum = "4S YENİ AL + 1G ✓" if st4_yeni_al else "4S+1G AL ✓"
            artilar.append("Supertrend (10, 3) hem 4S hem Günlükte AL'da")
        elif st4_al or std_al:
            s_trend += 5
            st_durum = "4S YENİ AL ✓" if st4_yeni_al else ("4S AL · 1G SAT" if st4_al else "1G AL · 4S SAT")
        else:
            st_durum = "4S+1G SAT ✗"
            uyarilar.append("Supertrend hem 4S hem Günlükte SAT'ta")

        # === SÜTUN 2: GİRİŞ, RİSK & BOŞLUK (max 35 · sıfır bedava puan) ===
        d_t3_ok = (cd > t3_d) and (t3_d > pt3_d)
        t3_4_yesil = t3_4 > pt3_4
        t3_4_yeni = t3_4_yesil and (pt3_4 <= p2t3_4)
        t3_4_ok = (c4 > t3_4) and t3_4_yesil
        e34_4_atr = (fiyat_canli - e34_4) / atr_d if (np.isfinite(atr_d) and atr_d > 0) else 0.0
        e34_4_cross = (c4 > e34_4) and (pc4 <= pe34_4)

        taze_kirilim = (1 <= bars_above_e34 <= 3) or (1 <= bars_st_al <= 3) or e34_4_cross or t3_4_yeni or st4_yeni_al
        yorgun_trend = (bars_above_e34 >= 12) and (not retest_var) and (d_e34_uzak_pct > 4.0)

        # 2A) Günlük EMA34 şişmemiş altın bölge kalibrasyonu (max 9)
        ema34_acik_ceza = False
        if fiyat_canli > e34_d and d_e34_uzak_pct <= 2.5 and d_e34_atr <= 1.5:
            s_giris += (9 if (d_t3_ok and e34_d >= e34_d_eski) else 7)
            d_e34_durum = f"+%{d_e34_uzak_pct:.1f} ({d_e34_atr:.1f} ATR ✓)"
            artilar.append(f"1G EMA34 şişmemiş altın bölgede (+%{d_e34_uzak_pct:.1f})")
        elif fiyat_canli > e34_d and d_e34_uzak_pct <= 4.0 and d_e34_atr <= 1.8:
            s_giris += 6
            d_e34_durum = f"+%{d_e34_uzak_pct:.1f} ({d_e34_atr:.1f} ATR ✓)"
            artilar.append(f"1G EMA34 uygun giriş bandında (+%{d_e34_uzak_pct:.1f})")
        elif fiyat_canli > e34_d:
            s_giris += 2
            ema34_acik_ceza = True
            d_e34_durum = f"+%{d_e34_uzak_pct:.1f} ({d_e34_atr:.1f} ATR ⚠)"
        elif d_e34_atr >= -0.8:
            s_giris += 4
            d_e34_durum = f"EŞİKTE ({d_e34_uzak_pct:.1f}%)"
        else:
            d_e34_durum = f"ALTI ({d_e34_uzak_pct:.1f}%) ✗"
            uyarilar.append(f"Günlük EMA34 ({e34_d:.2f}) altında")

        # 4S etiketleri (kart gosterimi)
        t3_4_durum = "YENİ AL ✓" if (t3_4_ok and t3_4_yeni) else ("AL ✓" if t3_4_ok else "SAT ✗")
        if fiyat_canli > e34_4 and e34_4_atr <= 1.8:
            e34_4_durum = "KIRILIM ✓" if e34_4_cross else f"{e34_4_atr:.1f}ATR ✓"
        elif fiyat_canli > e34_4:
            e34_4_durum = f"{e34_4_atr:.1f}ATR ⚠"
        else:
            e34_4_durum = "ALTI ✗"

        # 2B) Tazelik / Retest (3) + VCP (2)
        if taze_kirilim:
            s_giris += 3
            artilar.append("Taze kırılım (son 1-3 bar yeni geçiş)")
        elif retest_var:
            s_giris += 3
            artilar.append("EMA34/T3 destek onayından (retest) tepki")
        if vcp_var:
            if fiyat_canli > e34_d and cd > op_d:
                s_giris += 2
                artilar.append("Volatilite sıkışmasından (VCP) yukarı çıkış")
            elif fiyat_canli >= e34_d * 0.99:
                s_giris += 2
                artilar.append("Volatilite sıkışması (VCP) — kırılım eşiğinde")
            else:
                s_giris += 1
                artilar.append("Volatilite daralması (sıkışma — henüz EMA34 altı)")

        # 2C) Net R:R (max 10)
        if rr_orani >= 2.5:
            s_giris += 10
        elif rr_orani >= 2.0:
            s_giris += 8
        elif rr_orani >= 1.7:
            s_giris += 5
        elif rr_orani >= 1.35:
            s_giris += 2
        if rr_orani < 1.7:
            uyarilar.append(f"Risk/Ödül oranı dar ({rr_orani:.2f}R)")

        # 2D) Önündeki yatay R1/R2 direnç boşluğu (ATR cinsinden, max 6)
        r1_yatay = None
        for sr_anahtar in ("r1", "r2"):
            sr_lv = sr_top5.get(sr_anahtar)
            if isinstance(sr_lv, dict) and str(sr_lv.get("kaynak", "")).startswith(("Yatay", "52H", "Kırılan 52H", "Dönem", "Gövde")):
                r1_yatay = sr_lv
                break
        if r1_yatay is None or not (np.isfinite(atr_d) and atr_d > 0):
            s_giris += 6
        else:
            r1_gap_atr = max(0.0, (float(r1_yatay["fiyat"]) - fiyat_canli) / atr_d)
            if r1_gap_atr >= 2.0:
                s_giris += 6
            elif r1_gap_atr >= 1.0:
                s_giris += 4
            elif r1_gap_atr >= 0.5:
                s_giris += 2

        # 2E) Tok yeşil mum + stop disiplini (0.85–1.75 ATR, max 3) + sağlıklı ATR bandı (max 2)
        atr_pct = (atr_d / cd * 100.0) if (np.isfinite(atr_d) and cd > 0) else 0.0
        stop_disiplin = np.isfinite(atr_d) and atr_d > 0 and (0.85 <= risk_atr <= 1.75)
        if cd > op_d and kg_d >= 0.55 and stop_disiplin:
            s_giris += 3
        elif cd >= op_d and kg_d >= 0.45:
            s_giris += 1
        if 1.5 <= atr_pct <= 6.5:
            s_giris += 2

        # ADX etiketleme (kart gosterimi)
        adx_ok = np.isfinite(adx_d) and np.isfinite(pdi_d) and np.isfinite(mdi_d)
        adx_yukseliyor = np.isfinite(adx_prev3) and (adx_d > adx_prev3)
        if adx_ok and adx_d >= 20.0 and pdi_d > mdi_d and adx_yukseliyor:
            adx_durum = f"{adx_d:.0f} ↑ Güçlü ✓"
            artilar.append(f"ADX ({adx_d:.0f} ↑) yükselen trend gücü")
        elif adx_ok and adx_d >= 15.0 and pdi_d > mdi_d and adx_yukseliyor:
            adx_durum = f"{adx_d:.0f} ↑ Başlıyor"
        elif adx_ok and adx_d >= 20.0 and pdi_d > mdi_d:
            adx_durum = f"{adx_d:.0f} ↓ Yatay"
        elif adx_ok and adx_d >= 20.0 and mdi_d > pdi_d:
            adx_durum = f"{adx_d:.0f} Satış Baskılı"
        else:
            adx_durum = f"{adx_d:.0f} Zayıf" if np.isfinite(adx_d) else "—"

        # === SÜTUN 3: PARA GİRİŞİ & LİDERLİK (max 35 · sıfır bedava puan) ===
        # 3A) Dengeli RS (0.60 * 1A + 0.40 * 10G) (max 14)
        if rs >= 6.0:
            s_para += 14
            artilar.append(f"Endeks lideri (RS {rs:+.1f}% · 1A:{rs_1d:+.1f}% / 10G:{rs_4s:+.1f}%)")
        elif rs >= 3.0:
            s_para += 11
            artilar.append(f"XU100'den pozitif ayrışıyor (RS {rs:+.1f}% · 1A:{rs_1d:+.1f}%)")
        elif rs >= 1.0:
            s_para += 8
        elif rs >= 0.0:
            s_para += 5
        elif rs >= -2.0:
            s_para += 2
        else:
            uyarilar.append(f"XU100'den {rs:.1f}% geride (1A:{rs_1d:+.1f}%)")

        # 3B) Akıllı Hacim (RVOL + Akümülasyon + >=50M ₺ likidite tabanı) (max 9)
        h_p = 6 if hx_eff >= 1.8 else (4 if hx_eff >= 1.25 else (2 if hx_eff >= 0.90 else 0))
        if h_p < 2 and (htl_eff >= 50.0 or d_ciro_m >= 50.0):
            h_p = 2
        if akumulasyon_ok:
            h_p = min(9, h_p + 3)
            artilar.append(f"Kurumsal akümülasyon (yeşil mum hacmi baskın · {hx_eff:.1f}x)")
        elif hx_eff >= 1.4:
            artilar.append(f"RVOL {hx_eff:.1f}x ({htl_eff:.1f}M ₺) güçlü para girişi")
        s_para += h_p

        # 3C) MACD (4) + RSI (2) (max 6)
        macd_4_ok = (macd_4 > sig_4) and (hist_4 >= phist_4)
        macd_d_ok = (macd_d_now > sig_d_now) or (hist_d_now > hist_d_prev and cd > 0 and hist_d_now > -(cd * 0.005))
        if is_fb_1g:
            if macd_d_now > sig_d_now:
                s_para += 2
                macd_durum = "1G Yedek AL ✓"
            elif macd_d_ok:
                s_para += 1
                macd_durum = "1G POZİTİF"
            else:
                macd_durum = "ZAYIF ✗"
        elif macd_4_ok and (macd_d_now > sig_d_now):
            s_para += 4
            macd_durum = "4S+1G AL ✓"
            artilar.append("4S + Günlük MACD çifte pozitif")
        elif macd_4_ok or macd_d_ok:
            s_para += 2
            macd_durum = "4S AL ✓" if macd_4_ok else "1G POZİTİF"
        else:
            macd_durum = "ZAYIF ✗"

        if 48.0 <= rsi_4 <= 65.0 and (not np.isfinite(rsi_ema_4) or rsi_4 >= rsi_ema_4):
            s_para += 2
        elif 45.0 <= rsi_4 <= 68.0:
            s_para += 1
        elif rsi_4 > 71.0:
            uyarilar.append(f"RSI ({rsi_4:.1f}) aşırı alım bölgesinde")

        # 3D) Bağımsız Aile Konsensüsü (max 6 · MALİBABA dahil)
        a_list = list(it.get("AILELER", it["GRUPLAR"]))
        st_list_v5 = list(it.get("STRATEJILER", []))
        if sym in mb_set:
            if "MALİBABA" not in a_list:
                a_list.append("MALİBABA")
            if not any("MALİBABA" in str(x).upper() for x in st_list_v5):
                st_list_v5.append("MALİBABA (1G)")
        a_n = len(a_list)
        c_p = 6 if a_n >= 4 else (5 if a_n == 3 else (3 if a_n == 2 else (1 if a_n == 1 else 0)))
        if a_n >= 2:
            artilar.append(f"{a_n} bağımsız strateji ailesinden ortak onay")
        s_para += c_p

        # Teyitli RSI Pozitif Uyumsuzluk (trend liderlerinin tavanini dusurmez; +2 bonus)
        div_var = div4_var or div1d_var
        div_metin = f"4S:{div4_txt} · 1G:{div1d_txt}" if (div4_var and div1d_var) else (f"4S {div4_txt}" if div4_var else (f"1G {div1d_txt}" if div1d_var else ""))
        div_bonus = 2 if div_var else 0
        if div_var:
            artilar.append(f"🧲 RSI Pozitif Uyumsuzluk ({div_metin})")

        # --- RİSK CEZALARI (ÜST FİTİL · EMA200 DUVARI · YORGUN TREND · EMA34 AÇILMA) ---
        if kg_d < 0.40 or (c4 <= op4 and kg < 0.35):
            ceza -= 5
            uyarilar.append("Üst satış fitili / zayıf mum kapanışı (-5)")
        if e200_duvar_yakin:
            ceza -= 4
            uyarilar.append(f"Günlük EMA200 ({e200_d:.2f}) duvarına +%{e200_duvar_pct:.1f} kaldı (-4)")
        if yorgun_trend:
            ceza -= 4
            uyarilar.append(f"{bars_above_e34} gündür aralıksız EMA34 üstü — yorgun trend (-4)")
        if ema34_acik_ceza:
            _acik_det = f"+%{d_e34_uzak_pct:.1f} · {d_e34_atr:.1f} ATR" if (np.isfinite(d_e34_atr) and d_e34_atr > 1.8) else f"+%{d_e34_uzak_pct:.1f}"
            uyarilar.append(f"EMA34'ten açılmış ({_acik_det}) — düşük giriş puanı")
        if t3_hizli_not:
            uyarilar.append(f"1G T3'ten hızlı ayrışma (+%{d_t3_uzak_pct:.1f}) — kademeli giriş uygun")

        puan = int(max(0, min(100, s_trend + s_giris + s_para + div_bonus + ceza)))
        ceza_str = f" · Ceza {ceza}" if ceza < 0 else ""
        div_str = f" · Uyum +{div_bonus}" if div_bonus > 0 else ""
        skor_kirilim = f"Trend {s_trend}/30 · Giriş/R:R {s_giris}/35 · Para/RS {s_para}/35{div_str}{ceza_str}"

        # --- SERT VETO TESPİTİ (Skor, D1-R2 ve Yorumlar yine tam hesaplanir) ---
        hard_veto = None
        if erken_veto is not None:
            hard_veto = erken_veto
        elif s_trend < 12:
            hard_veto = ("trend", f"📉 Trend Ön Koşulu (Trend {s_trend}/30 < 12)")
        elif r1_izleme_aday and puan < ILK10_MIN_SKOR:
            hard_veto = ("direnc", f"🧱 R1 Duvarı ({r1_f:.2f} · {rr_orani:.1f}R / R2:{rr_r2:.1f}R)")

        # Ikincil kritik veto etiketi (orn. sig tahta + dar R:R ayni anda gorunsun)
        ikincil_veto = ""
        if hard_veto is not None and hard_veto[0] != "direnc" and rr_orani < 1.35:
            ikincil_veto = f"⚖️ {rr_orani:.1f}R"
        elif hard_veto is not None and hard_veto[0] != "trend" and s_trend < 12:
            ikincil_veto = f"📉 Trend {s_trend}"

        # --- VETO 3B: DENGELİ ENDEKS SAVUNMA MODU (A+C) + 4S+1G ST SAT KORUMASI + HİSTEREZİS ---
        # Zayif endekste: en az bir Supertrend (4S veya 1G) AL olmali + RS/Skor esigi
        st_her_iki_sat = (not st4_al) and (not std_al)
        if onceki_hazir:
            savunma_gecti = (not st_her_iki_sat) and (
                (rs >= 2.6 and puan >= 67)
                or (rs >= 1.2 and puan >= 75)
                or (rs >= 1.5 and puan >= 69 and a_n >= 2)
            )
        else:
            savunma_gecti = (not st_her_iki_sat) and (
                (rs >= 3.0 and puan >= 70)
                or (rs >= 1.5 and puan >= 78)
                or (rs >= 1.8 and puan >= 72 and a_n >= 2)
            )
        # Onceki kosuda HAZIR olan hisse icin 4 puanlik histerezis koruma tamponu (gun ici flip-flop onleme)
        hazir_min_skor = max(ILK10_MIN_SKOR, TOP5_MIN_SKOR - 4) if onceki_hazir else TOP5_MIN_SKOR
        endeks_takildi = bool((hard_veto is None) and endeks_zayif and not savunma_gecti)
        skor_takildi = bool((hard_veto is None) and (not endeks_takildi) and (puan < hazir_min_skor))
        if hard_veto is not None:
            veto_not_i10 = hard_veto[1]
            durum_kod_i10 = "VETO"
        elif r1_izleme_aday:
            r1_not_base = f"🧱 R1 Kırılımı Bekle ({r1_f:.2f} · R2: {rr_r2:.1f}R)"
            if yari_sig_uyari:
                r1_not_base += f" · 💧 Yarı-Sığ ({d_medyan_ciro_m:.1f}M)"
            if endeks_takildi:
                r1_not_base += " · 🛡️ Endeks Savunma"
                endeks_takildi = False
            veto_not_i10 = r1_not_base
            durum_kod_i10 = "IZLEME"
        elif yari_sig_uyari:
            veto_not_i10 = f"💧 Yarı-Sığ ({d_medyan_ciro_m:.1f}M ₺ · Yarım Pozisyon)"
            if endeks_takildi:
                veto_not_i10 += " · 🛡️ Endeks Savunma"
            durum_kod_i10 = "IZLEME"
        elif endeks_takildi:
            eksik = []
            if st_her_iki_sat:
                eksik.append("4S+1G ST SAT — Teyit Bekle")
            if puan < 70:
                eksik.append(f"Skor {puan}<70")
            elif a_n >= 2 and puan >= 72 and rs < 1.8:
                eksik.append(f"Skor {puan} · RS {rs:+.1f}%<+1.8% (2+ Aile)")
            elif puan < 78 and rs < 3.0:
                eksik.append(f"Skor {puan} · RS {rs:+.1f}%<+3%")
            if rs < 1.5:
                eksik.append(f"RS {rs:+.1f}%<+1.5%")
            veto_not_i10 = f"🛡️ Endeks Savunma ({' · '.join(eksik) if eksik else f'Skor {puan} / RS {rs:+.1f}%'})"
            durum_kod_i10 = "IZLEME"
        elif skor_takildi:
            veto_not_i10 = f"📉 Düşük Skor ({puan}<{TOP5_MIN_SKOR})"
            durum_kod_i10 = "IZLEME"
        else:
            veto_not_i10 = ""
            durum_kod_i10 = "HAZIR"

        if puan >= 80:
            derece = "🔥 A+ KURUMSAL ONAY"
        elif puan >= 70:
            derece = "✅ A GÜÇLÜ ADAY"
        elif puan >= ILK10_MIN_SKOR:
            derece = "🟡 B İZLENEBİLİR"
        else:
            derece = "⚪ C ZAYIF"

        # --- SETUP KİMLİĞİ & İDEAL ALIM BÖLGESİ ---
        if vcp_var and fiyat_canli > e34_d:
            setup_tip = "💣 SIKIŞMA PATLAMASI"
        elif div_var:
            setup_tip = "🧲 DİP DÖNÜŞÜ"
        elif vcp_var:
            setup_tip = "💣 SIKIŞMA PATLAMASI"
        elif taze_kirilim:
            setup_tip = "🎯 TAZE KIRILIM"
        elif retest_var:
            setup_tip = "🔄 ONAY / RETEST"
        else:
            setup_tip = "🚀 TREND DEVAMI"

        stop_taban_min = min(fiyat_canli, max(stop_fiyat + 0.01, stop_fiyat * 1.005))
        pullback_veto_mu = bool(hard_veto is not None and hard_veto[0] in ("uzaklik", "tavan"))
        if (d_e34_uzak_pct > 6.5 or pullback_veto_mu) and np.isfinite(e34_d) and e34_d > 0:
            # Sismis / tavan-uzaklik vetolu hissede ideal alim bandi guncel fiyata uzanmaz, gercek pullback bolgesinde (EMA34..D1) kalir
            pb_alt = round(max(stop_taban_min, min(e34_d, fiyat_canli * 0.97)), 2)
            pb_ust_ref = d1_f if (np.isfinite(d1_f) and pb_alt < d1_f < fiyat_canli * 0.985) else min(e34_d * 1.035, fiyat_canli * 0.975)
            alim_alt = pb_alt
            alim_ust = round(max(pb_alt, min(pb_ust_ref, fiyat_canli * 0.985)), 2)
        else:
            taban_adaylar = [v for v in (e34_d, t3_d) if np.isfinite(v) and v > 0 and v <= fiyat_canli]
            if np.isfinite(d1_f) and stop_fiyat < d1_f <= fiyat_canli:
                taban_adaylar.append(d1_f)
            destek_taban = max(taban_adaylar, default=fiyat_canli * 0.97)
            if np.isfinite(d1_f) and stop_fiyat < d1_f <= fiyat_canli and destek_taban < d1_f:
                destek_taban = d1_f
            alim_alt = round(max(stop_taban_min, destek_taban), 2)
            alim_ust = round(min(fiyat_canli, max(alim_alt * 1.015, destek_taban * 1.030)), 2)
            if alim_alt > alim_ust:
                alim_alt = round(max(stop_taban_min, min(destek_taban, fiyat_canli * 0.985)), 2)
                alim_ust = round(max(alim_alt, fiyat_canli), 2)
        if hard_veto is not None and hard_veto[0] == "satis":
            giris_durum = "🔴 Sert Satış (Taban Bekle)"
        elif hard_veto is not None and hard_veto[0] in ("tavan", "uzaklik"):
            giris_durum = "🔴 Şişmiş (Düzeltme Bekle)"
        elif d_e34_uzak_pct < -0.5:
            giris_durum = "🔴 EMA34 Altı (Teyit Bekle)"
        elif d_e34_uzak_pct < 0.0:
            giris_durum = "🟡 EMA34 Eşiğinde"
        elif d_e34_uzak_pct > 6.5:
            giris_durum = "🔴 Şişmiş (Düzeltme Bekle)"
        elif d_e34_uzak_pct <= 2.5 and d_t3_uzak_pct <= 3.0:
            giris_durum = "🟢 İdeal"
        else:
            giris_durum = "🟡 Kademeli"

        # --- YATIRIMCI KARAR ÖZETİ (ÜST KART: TEK CÜMLE NET KARAR + GÜÇ ÇİPLERİ + RİSK/ŞART) ---
        ozet_guc = []
        if np.isfinite(e34_d) and e34_d > 0:
            if 0.0 <= d_e34_uzak_pct <= 2.5:
                ozet_guc.append(f"EMA34'e yapışık ({d_e34_uzak_pct:+.1f}%)")
            elif 2.5 < d_e34_uzak_pct <= 6.5:
                ozet_guc.append(f"EMA34 üstü ({d_e34_uzak_pct:+.1f}%)")
        if w_t3_yesil and w_t3_ustunde and d_e200_ok:
            ozet_guc.append("1H T3 AL & EMA200 üstü")
        elif w_t3_yesil and w_t3_ustunde:
            ozet_guc.append("1H T3 AL")
        elif d_e200_ok:
            ozet_guc.append("EMA200 üstü")
        elif w_t3_yesil or w_t3_ustunde:
            ozet_guc.append("1H T3 dönüşte")
        if st4_al and std_al:
            ozet_guc.append("4S+1G ST AL")
        elif std_al:
            ozet_guc.append("1G ST AL")
        elif st4_al:
            ozet_guc.append("4S ST AL")
        if taze_kirilim:
            ozet_guc.append("Taze kırılım")
        elif retest_var:
            ozet_guc.append("Retest onayı")
        elif vcp_var:
            ozet_guc.append("VCP sıkışma")
        if rs >= 2.0:
            ozet_guc.append(f"Endeks üstü (RS {rs:+.1f}%)")
        if hx_eff >= 1.5:
            ozet_guc.append(f"Hacim {hx_eff:.1f}x")
        elif akumulasyon_ok:
            ozet_guc.append("Akümülasyon ✓")
        ozet_guc = ozet_guc[:4]

        # Tek bakışta net aksiyon cümlesi
        d1_kisa = f"{d1_f:.2f} ₺" if np.isfinite(d1_f) else f"{alim_alt:.2f} ₺"
        r2_kisa = f"{r2_f:.2f} ₺" if np.isfinite(r2_f) else f"{hedef_r2_pot:.2f} ₺"
        if hard_veto is not None and hard_veto[0] == "likidite":
            ozet_str = (
                f"İşlem derinliği düşük (20G medyan {d_medyan_ciro_m:.1f}M ₺ < 12M ₺) — "
                f"teknik görünüm ne olursa olsun sığ tahtada pozisyon boyutunda temkinli olunmalı."
            )
        elif hard_veto is not None and hard_veto[0] == "satis":
            gp_txt_o = f"{float(gunluk_pct):+.1f}%" if isinstance(gunluk_pct, (int, float)) and np.isfinite(gunluk_pct) else "≤-%5"
            ozet_str = (
                f"Gün içinde sert satış baskısı ({gp_txt_o}) var — "
                f"düşen bıçağa atlamak yerine taban oluşumu ve hacimli tepki teyidi beklenmeli."
            )
        elif d_e34_uzak_pct < -0.5:
            ozet_str = (
                f"Fiyat 1G EMA34 ({e34_d:.2f} ₺) altında satıcı baskısında — "
                f"erken dip yakalamak yerine EMA34 üstü günlük kapanışla dönüş teyidi beklenmeli."
            )
        elif d_e34_uzak_pct > 6.5 or (hard_veto is not None and hard_veto[0] in ("uzaklik", "tavan")):
            if d_e34_uzak_pct > 6.5:
                ozet_str = (
                    f"Momentum güçlü ancak fiyat kısa vadede açılmış (EMA34 {d_e34_uzak_pct:+.1f}%) — "
                    f"bu seviyeden kovalamak yerine {alim_alt:.2f}–{alim_ust:.2f} ₺ bandına geri çekilme beklenmeli."
                )
            else:
                pb_hedef_txt = f"{e34_d:.2f}–{d1_kisa}" if (np.isfinite(d1_f) and d1_f > e34_d) else f"{e34_d:.2f} ₺ (EMA34)"
                v_det = hard_veto[1] if hard_veto else f"EMA34 {d_e34_uzak_pct:+.1f}%"
                ozet_str = (
                    f"Kısa vadede hızlı prim/kopuş var ({v_det}) — "
                    f"kovalamak yerine {pb_hedef_txt} çevresine sindirme ve onay testi beklenmeli."
                )
        elif r1_izleme_aday and hard_veto is None:
            if taze_kirilim and 0.0 <= d_e34_uzak_pct <= 2.5:
                guc_giris = "EMA34'e yapışık taze kalkış var"
            elif w_t3_yesil and w_t3_ustunde and rs >= 2.0:
                guc_giris = "Haftalık T3 AL ve endeks üstü güç var"
            elif rs >= 2.0:
                guc_giris = "Endeks üstü göreceli güç var"
            else:
                guc_giris = "EMA34 üstü pozitif yapı oluşmuş"
            ozet_str = (
                f"{guc_giris} fakat önü yakın R1 direnciyle ({r1_f:.2f} ₺ · {rr_orani:.1f}R) daralıyor; "
                f"{r1_f:.2f} ₺ üstü hacimli kırılımda R2 ({r2_kisa} · {rr_r2:.1f}R) yolu açılır."
            )
        elif durum_kod_i10 == "HAZIR":
            if st_list_v5:
                ozet_str = (
                    f"Trend ve göreceli güç uyumlu, fiyat şişmemiş bölgede (EMA34 {d_e34_uzak_pct:+.1f}%) — "
                    f"{alim_alt:.2f}–{alim_ust:.2f} ₺ bandında {stop_fiyat:.2f} ₺ stoplu, {hedef_fiyat:.2f} ₺ ({rr_orani:.1f}R) hedefli kademeli alıma uygun."
                )
            else:
                ozet_str = (
                    f"Bugün aktif tarama sinyali üretmese de ana trend ve ödül/risk dengesi güçlü ({rr_orani:.1f}R) — "
                    f"{alim_alt:.2f}–{alim_ust:.2f} ₺ bandı ({stop_fiyat:.2f} ₺ stop · {hedef_fiyat:.2f} ₺ hedef) emir pususu için takip edilebilir."
                )
        elif durum_kod_i10 == "IZLEME" and yari_sig_uyari:
            ozet_str = (
                f"Teknik yapı olumlu ({puan}/100 · {rr_orani:.1f}R) ancak tahta yarı-sığ ({d_medyan_ciro_m:.1f}M ₺ medyan) — "
                f"yalnızca küçük/yarım pozisyon disipliniyle {alim_alt:.2f}–{alim_ust:.2f} ₺ bandında izlenmeli."
            )
        elif durum_kod_i10 == "IZLEME" and st_her_iki_sat:
            ozet_str = (
                f"Haftalık/EMA34 yapısı ve R:R dengesi güçlü ({rr_orani:.1f}R) ancak Supertrend hem 4S hem 1G'de SAT'ta — "
                f"en az bir Supertrend (4S veya 1G) AL teyidi beklenmeli."
            )
        elif durum_kod_i10 == "IZLEME" and endeks_takildi:
            ozet_str = (
                f"Teknik görünüm olumlu ({puan}/100 · {rr_orani:.1f}R) fakat zayıf endeks savunma koşullarında ek teyit gerekiyor — "
                f"{alim_alt:.2f}–{alim_ust:.2f} ₺ destek bandında sabırla izlenmeli."
            )
        elif durum_kod_i10 == "IZLEME":
            ozet_str = (
                f"Teknik yapı dengeli ({puan}/100 · {rr_orani:.1f}R) ancak ALIM HAZIR eşiğinin ({TOP5_MIN_SKOR}) hafif altında — "
                f"{alim_alt:.2f}–{alim_ust:.2f} ₺ destek bandında hacim ve momentum artışı izlenmeli."
            )
        elif hard_veto is None and puan >= 70 and rr_orani >= 1.8 and 0.0 <= d_e34_uzak_pct <= 4.0 and (st4_al or std_al):
            ozet_str = (
                f"Bugün aktif tarama sinyali üretmese de ana trend ve ödül/risk dengesi güçlü ({rr_orani:.1f}R) — "
                f"{alim_alt:.2f}–{alim_ust:.2f} ₺ bandı ({stop_fiyat:.2f} ₺ stop · {hedef_fiyat:.2f} ₺ hedef) emir pususu için takip edilebilir."
            )
        elif hard_veto is not None and hard_veto[0] == "direnc":
            ozet_str = (
                f"Mevcut fiyatta üst direnç yakın olduğu için ödül/risk oranı dar ({rr_orani:.1f}R) — "
                f"D1 desteğine ({d1_kisa}) çekilme veya direnç üstü hacimli kırılım beklenmeli."
            )
        else:
            ozet_str = (
                f"Orta vadeli trend teyidi henüz zayıf ({puan}/100) — "
                f"net hacimli kırılım ve trend onayı oluşmadan acele edilmemeli."
            )

        # Tekrarsız risk / beklenen şart listesi
        ozet_risk = []
        if veto_not_i10:
            ozet_risk.append(veto_not_i10)
        for u_item in uyarilar[:2]:
            u_low = u_item.lower()
            if veto_not_i10:
                v_low = veto_not_i10.lower()
                if ("r1 kırılımı" in v_low or "r1 duvarı" in v_low) and ("yakın r1" in u_low or "risk/ödül oranı dar" in u_low):
                    continue
                if ("düşük r:r" in v_low or "60g direnç" in v_low) and ("risk/ödül oranı dar" in u_low):
                    continue
                if ("pullback bekle" in v_low or "aşırı uzak" in v_low) and ("ema34'ten açılmış" in u_low):
                    continue
                if "st sat" in v_low and "supertrend" in u_low:
                    continue
            ozet_risk.append(u_item)
        if (not d_e200_ok) and np.isfinite(e200_d) and e200_d > 0 and len(ozet_risk) < 3:
            e200_pct_k = (fiyat_canli - e200_d) / e200_d * 100.0
            if not any("ema200" in x.lower() for x in ozet_risk):
                ozet_risk.append(f"EMA200 ({e200_d:.2f}) altında ({e200_pct_k:+.1f}%)")

        kayit_v5 = {
            **it,
            "STRATEJILER": st_list_v5,
            "AILELER": a_list,
            "AILE_STR": " + ".join(a_list) if a_list else it.get("AILE_STR", it.get("GRUP_STR", "")),
            "RSI": round(float(rsi_4), 1),
            "TARAMA_FIYATI": tarama_fiyati,
            "FIYAT": fiyat_canli,
            "SAAT_15M": saat_15m,
            "GUNLUK_PCT": gunluk_pct,
            "SKOR": puan,
            "SKOR_KIRILIM": skor_kirilim,
            "DERECE": derece,
            "SETUP_TIP": setup_tip,
            "DURUM_KOD": durum_kod_i10,
            "VETO_NOT": veto_not_i10,
            "E34_UZAK_PCT": round(float(d_e34_uzak_pct), 2),
            "ALIM_ALT": alim_alt,
            "ALIM_UST": alim_ust,
            "GIRIS_DURUM": giris_durum,
            "OZET_GUC": ozet_guc,
            "OZET_RISK": ozet_risk,
            "AKUM_OK": akumulasyon_ok,
            "W_DURUM": w_durum,
            "D_E34_DURUM": d_e34_durum,
            "D_E34_VAL": round(e34_d, 2),
            "D_T3_OK": d_t3_ok,
            "D_E200_TAG": d_e200_tag,
            "ST_DURUM": st_durum,
            "T3": round(t3_4, 2),
            "T3_DURUM": t3_4_durum,
            "EMA34": round(e34_4, 2),
            "EMA34_DURUM": e34_4_durum,
            "MACD_DURUM": macd_durum,
            "ATR_PCT": round(atr_pct, 2),
            "ADX_DURUM": adx_durum,
            "DIV_VAR": div_var,
            "DIV_METIN": div_metin,
            "HACIM_X": hx_eff,
            "HACIM_M": htl_eff,
            "MEDYAN_CIRO_M": round(float(d_medyan_ciro_m), 1),
            "RS_FARK": rs,
            "RS_1G": rs_1d,
            "RS_4S": rs_4s,
            "STOP_FIYAT": round(stop_fiyat, 2),
            "STOP_YUZDE": round(stop_yuzde, 2),
            "HEDEF_FIYAT": round(hedef_fiyat, 2),
            "HEDEF_YUZDE": round(hedef_yuzde, 2),
            "T1_FIYAT": t1_fiyat,
            "RR": round(rr_orani, 1),
            "RR_R2": round(rr_r2, 1),
            "IKINCIL_VETO": ikincil_veto,
            "P52": int(round(max(0.0, min(100.0, (fiyat_canli - l52_val) / (h52_val - l52_val) * 100.0)))) if (np.isfinite(h52_val) and np.isfinite(l52_val) and h52_val > l52_val) else None,
            "MAJOR_PUSULA": major_pusula if np.isfinite(major_pusula) else None,
            "H52_VAL": round(h52_val, 2) if np.isfinite(h52_val) else None,
            "L52_VAL": round(l52_val, 2) if np.isfinite(l52_val) else None,
            "SR": sr_top5,
            "OZET_STR": ozet_str,
            "ARTILAR": artilar[:5],
            "UYARILAR": uyarilar[:2],
            "_ST4_AL": st4_al,
            "_STD_AL": std_al,
            "_T3_4_OK": t3_4_ok,
            "_E34_4_UST": bool(fiyat_canli > e34_4),
            "_MACD4_OK": macd_4_ok,
            "_W_YESIL": w_t3_yesil,
            "_W_UST": w_t3_ustunde,
            "_W_T3_VAL": round(float(w_t3_val), 2) if np.isfinite(w_t3_val) else None,
            "_W_E34_VAL": round(float(w_e34_val), 2) if np.isfinite(w_e34_val) else None,
            "_D_T3_VAL": round(float(t3_d), 2) if np.isfinite(t3_d) else None,
            "_D_E200_OK": d_e200_ok,
            "_D_E200_VAL": round(float(e200_d), 2) if np.isfinite(e200_d) else None,
            "_RSI4_EMA": round(float(rsi_ema_4), 1) if np.isfinite(rsi_ema_4) else None,
            "_RSI4_PREV": round(float(prev_rsi_4), 1) if isinstance(prev_rsi_4, (int, float)) and np.isfinite(prev_rsi_4) else None,
            "_D_RSI": round(float(d["RSI14"].iloc[-1]), 1) if np.isfinite(d["RSI14"].iloc[-1]) else None,
            "_D_RSI_YUK": bool(len(d) >= 2 and np.isfinite(d["RSI14"].iloc[-1]) and np.isfinite(d["RSI14"].iloc[-2]) and float(d["RSI14"].iloc[-1]) > float(d["RSI14"].iloc[-2])),
            "_DIV4_VAR": bool(div4_var),
            "_DIV1D_VAR": bool(div1d_var),
            "_IS_FALLBACK_1G": bool(m.get("is_fallback_1g", False)),
            "_E34_D_OK": bool(fiyat_canli > e34_d),
            "_S_TREND": s_trend,
            "_S_GIRIS": s_giris,
            "_S_PARA": s_para,
            "_DIV_BONUS": div_bonus,
            "_CEZA": ceza,
        }
        return kayit_v5, hard_veto, endeks_takildi, skor_takildi


def akilli_top5_sec(
    tum_birlesik: list,
    skor_verisi: dict,
    df_1d_cache: dict,
    fiyat_15m_map: dict,
    xu100_info: dict,
    max_n: int = ILK10_MAX_ADET,
    kapanis_modu: bool = False,
    malibaba_set: set = None,
    analiz_cache_out: dict = None,
    tv_fiyat_map: dict = None,
    prev_i10_hazir: set = None,
):
    """
    FATHERPRO İLK10 (PRO v5) — 3 SÜTUNLU 100 PUANLIK SENTEZ + 2'Lİ EMİR PUSUSU (PULLBACK & R1 EŞİĞİ):
    1. Trend & Yapı (Haftalık T3 + EMA200 + Supertrend Çifte Kalkan)     : 30 Puan
    2. Giriş, Risk & Boşluk (EMA34/Tazelik/VCP + R:R + R1 + Mum/ATR)      : 35 Puan
    3. Para Girişi & Liderlik (Dengeli RS 1A+10G + Hacim + MACD/RSI + Aile): 35 Puan
    + Bonus: Teyitli RSI Pozitif Uyumsuzluk (+2, tavan 100)
    + Histerezis: Onceki kosuda HAZIR olan hisse icin 4 puanlik koruma tamponu
    """
    i10_list = []
    veto_adaylar = []
    pusu_pullback = []
    pusu_r1 = []
    veto_sayac = {"likidite": 0, "uzaklik": 0, "direnc": 0, "tavan": 0, "satis": 0, "trend": 0, "endeks": 0, "skor": 0}
    mb_set = malibaba_set if isinstance(malibaba_set, set) else set()
    cache_out = analiz_cache_out if isinstance(analiz_cache_out, dict) else None
    prev_hazir_set = prev_i10_hazir if isinstance(prev_i10_hazir, set) else set()

    for it in tum_birlesik:
        sym = it["SEMBOL"]
        res = _pro_v5_tek_hisse_analiz(
            sym=sym,
            it=it,
            m=skor_verisi.get(sym),
            df_d=df_1d_cache.get(sym),
            fiyat_15m_map=fiyat_15m_map,
            xu100_info=xu100_info,
            kapanis_modu=kapanis_modu,
            mb_set=mb_set,
            tv_fiyat_map=tv_fiyat_map,
            onceki_hazir=(sym in prev_hazir_set),
        )
        if res is None:
            continue
        kayit_v5, hard_veto, endeks_takildi, skor_takildi = res
        if cache_out is not None:
            cache_out[sym] = (kayit_v5, hard_veto)

        # 2'li Emir Pususu adaylari (yalnizca likit >= 15M ve taramadan cikmis guclu hisseler)
        med_c = float(kayit_v5.get("MEDYAN_CIRO_M", 0.0) or 0.0)
        if hard_veto is not None:
            vk_anahtar, vk_sebep = hard_veto
            veto_sayac[vk_anahtar if vk_anahtar in veto_sayac else "tavan"] += 1
            ik_v = str(kayit_v5.get("IKINCIL_VETO", "")).strip()
            tam_sebep = f"{vk_sebep} · {ik_v}" if ik_v else vk_sebep

            # Pullback Pususu: gitmis/primli ama likit + guclu trend + cekilme bandinda R:R yeterli
            _pb_ust = float(kayit_v5.get("ALIM_UST", 0.0) or 0.0)
            _pb_stp = float(kayit_v5.get("STOP_FIYAT", 0.0) or 0.0)
            _pb_hdf = float(kayit_v5.get("HEDEF_FIYAT", 0.0) or 0.0)
            _pb_rr = ((_pb_hdf - _pb_ust) / max(_pb_ust - _pb_stp, 0.01)) if (_pb_ust > _pb_stp > 0 and _pb_hdf > _pb_ust) else float(kayit_v5["RR"])
            if (
                vk_anahtar in ("uzaklik", "tavan")
                and med_c >= ILK10_MIN_MEDYAN_CIRO_M
                and kayit_v5["SKOR"] >= 55
                and int(kayit_v5.get("_S_TREND", 0)) >= 15
                and _pb_ust > _pb_stp > 0
                and _pb_ust <= float(kayit_v5["FIYAT"]) * 0.985
                and max(float(kayit_v5["RR"]), _pb_rr) >= 1.35
            ):
                pusu_pullback.append(kayit_v5)

            # R1 Kirilim Esigi Pususu: direnc vetosu yemis ama likit + Trend>=12 + R1 yakin + R2>=1.6R
            r1_lv = (kayit_v5.get("SR") or {}).get("r1")
            r1_pct_v = float(r1_lv["pct"]) if (isinstance(r1_lv, dict) and r1_lv.get("pct") is not None) else 99.0
            if (
                vk_anahtar == "direnc"
                and med_c >= ILK10_MIN_MEDYAN_CIRO_M
                and kayit_v5["SKOR"] >= 50
                and int(kayit_v5.get("_S_TREND", 0)) >= 12
                and 0.0 < r1_pct_v <= 4.0
                and float(kayit_v5.get("RR_R2", 0.0)) >= 1.6
            ):
                pusu_r1.append(kayit_v5)

            if not vk_sebep.startswith("🔻"):
                if vk_anahtar in ("uzaklik", "tavan"):
                    v_kat = "pullback"
                elif vk_anahtar == "direnc":
                    v_kat = "direnc"
                elif vk_anahtar == "likidite":
                    v_kat = "likidite"
                else:
                    v_kat = "trend"
                veto_adaylar.append({
                    "SEMBOL": sym, "SKOR": kayit_v5["SKOR"], "FIYAT": kayit_v5["FIYAT"], "GUNLUK_PCT": kayit_v5["GUNLUK_PCT"],
                    "RS_FARK": kayit_v5["RS_FARK"], "GRUP_STR": kayit_v5["AILE_STR"],
                    "SEKTOR": it.get("SEKTOR", ""), "SEBEP": tam_sebep, "KAT": v_kat,
                })
            continue

        if kayit_v5["SKOR"] >= ILK10_MIN_SKOR:
            i10_list.append(kayit_v5)
        else:
            if endeks_takildi:
                veto_sayac["endeks"] += 1
            elif skor_takildi:
                veto_sayac["skor"] += 1

        if kayit_v5["DURUM_KOD"] != "HAZIR":
            vn_s = str(kayit_v5.get("VETO_NOT", ""))
            v_kat = "endeks" if vn_s.startswith("🛡️") else ("direnc" if vn_s.startswith("🧱") else ("likidite" if vn_s.startswith("💧") else "skor"))
            veto_adaylar.append({
                "SEMBOL": sym, "SKOR": kayit_v5["SKOR"], "FIYAT": kayit_v5["FIYAT"], "GUNLUK_PCT": kayit_v5["GUNLUK_PCT"],
                "RS_FARK": kayit_v5["RS_FARK"], "GRUP_STR": kayit_v5["AILE_STR"], "SEKTOR": it.get("SEKTOR", ""),
                "SEBEP": vn_s, "KAT": v_kat,
            })

    # Siralama: HAZIR -> -SKOR -> -RR -> -RS -> |E34| -> SEMBOL
    i10_list.sort(key=lambda x: (0 if x["DURUM_KOD"] == "HAZIR" else 1, -x["SKOR"], -x["RR"], -x["RS_FARK"], abs(x.get("E34_UZAK_PCT", 99.0)), x["SEMBOL"]))
    secilen_ilk10 = i10_list[:max_n]
    secilen_set = {x["SEMBOL"] for x in secilen_ilk10}
    for _ov in i10_list[max_n:]:
        if _ov.get("DURUM_KOD") != "HAZIR":
            _vn_ov = str(_ov.get("VETO_NOT", ""))
            if _vn_ov.startswith("🛡️"):
                veto_sayac["endeks"] += 1
            elif _vn_ov.startswith("🧱"):
                veto_sayac["direnc"] += 1
            elif _vn_ov.startswith("💧"):
                veto_sayac["likidite"] += 1
            else:
                veto_sayac["skor"] += 1

    pusu_pullback.sort(key=lambda x: (-x["SKOR"], -x["RR"], -x["RS_FARK"], x["SEMBOL"]))
    pusu_r1 = [x for x in pusu_r1 if x["SEMBOL"] not in secilen_set]
    pusu_r1.sort(key=lambda x: (-x["SKOR"], -float(x.get("RR_R2", 0.0)), -x["RS_FARK"], x["SEMBOL"]))

    veto_adaylar_sirali = sorted(
        [va for va in veto_adaylar if va["SEMBOL"] not in secilen_set],
        key=lambda x: (-x["SKOR"], -x["RS_FARK"], x["SEMBOL"]),
    )
    return secilen_ilk10, veto_sayac, veto_adaylar_sirali[:18], pusu_pullback[:6], pusu_r1[:6]


def _hazirla_4s_skor_metrik(df_4h: pd.DataFrame, xu100_20b: float, kapanis_modu: bool = False) -> Optional[dict]:
    """Global filtreden elenmis hisseler icin de Rontgen arama motorunda 4S skor metriklerini uretir."""
    min_b = max(max(EMA_PERIYOTLARI), ANA_FIBO_PERIYOT, 35) + 15
    if df_4h is None or len(df_4h) < min_b:
        return None
    try:
        df_ind = tum_indikatorleri_ekle(df_4h)
        if len(df_ind) < 6:
            return None
        cur_row = df_ind.iloc[-1]
        prev_row = df_ind.iloc[-2]
        prev2_row = df_ind.iloc[-3]
        fiyat = float(cur_row["Close"])
        vol_now = float(cur_row["Volume"]) if np.isfinite(cur_row["Volume"]) else 0.0
        vol_sma = float(cur_row["VolSMA"]) if np.isfinite(cur_row["VolSMA"]) else 0.0
        hacim_orani = round(vol_now / vol_sma, 2) if vol_sma > 0 else 0.0
        hacim_tl_m = round((fiyat * vol_now) / 1_000_000.0, 2) if np.isfinite(fiyat * vol_now) else 0.0
        prev_vol = float(prev_row["Volume"]) if np.isfinite(prev_row["Volume"]) else 0.0
        prev_vsma = float(prev_row["VolSMA"]) if np.isfinite(prev_row["VolSMA"]) else 0.0
        prev_hx = round(prev_vol / prev_vsma, 2) if prev_vsma > 0 else 0.0
        prev_htl_m = round((float(prev_row["Close"]) * prev_vol) / 1_000_000.0, 2) if np.isfinite(prev_row["Close"]) else 0.0
        c_20_once = float(df_ind["Close"].iloc[-(RS_DIRENC_PERIYOT + 1)])
        rs_fark = round(((fiyat / c_20_once - 1.0) * 100.0) - xu100_20b, 2) if c_20_once > 0 else 0.0
        div_var, div_metin = _rsi_pozitif_uyumsuzluk_bul(df_ind)
        sqz_son5 = int(df_ind["SQZ_ON"].iloc[-5:].sum()) >= 2 if "SQZ_ON" in df_ind.columns else False
        ema_sik_son3 = bool((df_ind["EMA_SIKISMA_YUZDE"].iloc[-3:] <= 2.5).any()) if "EMA_SIKISMA_YUZDE" in df_ind.columns else False
        return {
            "close": fiyat,
            "prev_close": float(prev_row["Close"]),
            "open": float(cur_row["Open"]),
            "kapanis_gucu": _mum_kapanis_gucu(cur_row),
            "ema34": float(cur_row["EMA34"]),
            "prev_ema34": float(prev_row["EMA34"]),
            "ema34_eski": float(df_ind.iloc[-5]["EMA34"]),
            "t3": float(cur_row["T3"]),
            "prev_t3": float(prev_row["T3"]),
            "prev2_t3": float(prev2_row["T3"]),
            "st_val": float(cur_row["ST_VAL"]),
            "st_dir": int(cur_row["ST_DIR"]),
            "prev_st_dir": int(prev_row["ST_DIR"]),
            "macd": float(cur_row["MACD"]),
            "macd_sig": float(cur_row["MACD_SIG"]),
            "macd_hist": float(cur_row["MACD_HIST"]),
            "prev_macd_hist": float(prev_row["MACD_HIST"]),
            "rsi": float(cur_row["RSI14"]),
            "prev_rsi": float(prev_row["RSI14"]) if np.isfinite(prev_row["RSI14"]) else float(cur_row["RSI14"]),
            "rsi_ema": float(cur_row["RSI_EMA"]),
            "hacim_orani": hacim_orani,
            "prev_hacim_orani": prev_hx,
            "hacim_tl_m": hacim_tl_m,
            "prev_hacim_tl_m": prev_htl_m,
            "rs_fark": rs_fark,
            "div_var": div_var,
            "div_metin": div_metin,
            "sqz_son5": sqz_son5,
            "ema_sik_son3": ema_sik_son3,
            "son5_low": float(df_ind["Low"].iloc[-5:].min()),
        }
    except Exception:
        return None


def _fallback_1g_skor_metrik(df_d: pd.DataFrame, xu100_20b: float) -> Optional[dict]:
    """4S gecmisi kisa (orn. yeni halka arz) hisseler icin Rontgen arama motorunda 1G yedek metrik uretir."""
    if df_d is None or len(df_d) < 40:
        return None
    try:
        d = df_d.copy()
        e34 = hesapla_ema(d["Close"], 34)
        t3 = hesapla_tillson_t3(d, 5, 0.7)
        st_v, st_d = hesapla_supertrend(d, period=10, multiplier=3.0)
        mc, sg, hs = hesapla_macd(d["Close"])
        rsi = hesapla_rsi_wilder(d["Close"], 14)
        rsi_e = rsi.ewm(span=9, adjust=False).mean()
        c = float(d["Close"].iloc[-1])
        v = float(d["Volume"].iloc[-1]) if "Volume" in d.columns and np.isfinite(d["Volume"].iloc[-1]) else 0.0
        vsma = float(d["Volume"].iloc[-21:-1].mean()) if ("Volume" in d.columns and len(d) >= 22) else 0.0
        hx = round(v / vsma, 2) if vsma > 0 else 1.0
        htl = round((c * v) / 1_000_000.0, 2) if v > 0 else 0.0
        c10 = float(d["Close"].iloc[-11]) if len(d) >= 12 else c
        rs10 = round(((c / c10 - 1.0) * 100.0) - xu100_20b, 2) if c10 > 0 else 0.0
        return {
            "close": c, "prev_close": float(d["Close"].iloc[-2]), "open": float(d["Open"].iloc[-1]),
            "kapanis_gucu": _mum_kapanis_gucu(d.iloc[-1]),
            "ema34": float(e34.iloc[-1]), "prev_ema34": float(e34.iloc[-2]), "ema34_eski": float(e34.iloc[-5]),
            "t3": float(t3.iloc[-1]), "prev_t3": float(t3.iloc[-2]), "prev2_t3": float(t3.iloc[-3]),
            "st_val": float(st_v.iloc[-1]), "st_dir": int(st_d.iloc[-1]), "prev_st_dir": int(st_d.iloc[-2]),
            "macd": float(mc.iloc[-1]), "macd_sig": float(sg.iloc[-1]),
            "macd_hist": float(hs.iloc[-1]), "prev_macd_hist": float(hs.iloc[-2]),
            "rsi": float(rsi.iloc[-1]),
            "prev_rsi": float(rsi.iloc[-2]) if len(rsi) >= 2 and np.isfinite(rsi.iloc[-2]) else float(rsi.iloc[-1]),
            "rsi_ema": float(rsi_e.iloc[-1]),
            "hacim_orani": hx, "prev_hacim_orani": hx, "hacim_tl_m": htl, "prev_hacim_tl_m": htl,
            "rs_fark": rs10, "div_var": False, "div_metin": "", "sqz_son5": False, "ema_sik_son3": False,
            "son5_low": float(d["Low"].iloc[-5:].min()),
            "is_fallback_1g": True,
        }
    except Exception:
        return None


def _kisa_orta_vade_yorum_uret(k: dict) -> tuple:
    """PRO v5 teknik metriklerinden Kisa Vade (4S) ve Orta Vade (1G + 1H) Turkce yorum uretir."""
    # --- KISA VADE (4S) YORUMU ---
    st4 = bool(k.get("_ST4_AL", False))
    t3_4 = bool(k.get("_T3_4_OK", False))
    e4_ust = bool(k.get("_E34_4_UST", False))
    mc4 = bool(k.get("_MACD4_OK", False))
    rsi4 = float(k.get("RSI", 50.0))
    rs4 = float(k.get("RS_4S", 0.0))
    hx = float(k.get("HACIM_X", 1.0))
    e4_val = float(k.get("EMA34", 0.0))
    t3_val = float(k.get("T3", 0.0))
    f_now = float(k.get("FIYAT", 0.0))
    e4_pct = ((f_now - e4_val) / e4_val * 100.0) if (e4_val > 0 and f_now > 0) else 0.0
    e4_s = f"{e4_val:.2f} · {e4_pct:+.1f}%"
    is_fb = bool(k.get("_IS_FALLBACK_1G", False))
    tf_lbl = "1G yedek" if is_fb else "4S"

    kv_parca = []
    if st4 and t3_4 and e4_ust:
        kv_parca.append(f"{tf_lbl} görünüm güçlü pozitif: Supertrend ve T3 ({t3_val:.2f}) AL'da, fiyat {tf_lbl} EMA34 ({e4_s}) üstünde.")
    elif (st4 or t3_4) and e4_ust:
        kv_parca.append(f"{tf_lbl} görünüm toparlanıyor: Fiyat {tf_lbl} EMA34 ({e4_s}) üstünde, {'Supertrend' if st4 else tf_lbl + ' T3'} AL tarafında.")
    elif st4 or t3_4:
        kv_parca.append(f"{tf_lbl} görünüm kararsız/dönüş aşamasında: Kısa vadede {tf_lbl} EMA34 ({e4_s}) üstü kalıcılık aranmalı.")
    elif e4_ust:
        kv_parca.append(f"{tf_lbl} EMA34 ({e4_s}) üstünde tutunsa da Supertrend ve {tf_lbl} T3 ({t3_val:.2f}) henüz SAT'ta; kısa vade teyit için T3'ün yeşile dönmesi beklenmeli.")
    elif t3_val > 0 and f_now >= t3_val:
        kv_parca.append(f"{tf_lbl} görünüm baskılı: Fiyat {tf_lbl} T3 ({t3_val:.2f}) üstünde olsa da T3 eğimi henüz yeşile dönmedi ve Supertrend SAT'ta; kısa vade teyit için T3'ün yeşile dönmesi ve {tf_lbl} EMA34 ({e4_s}) üstü kapanış beklenmeli.")
    else:
        kv_parca.append(f"{tf_lbl} görünüm satıcılı/baskılı: Supertrend ve T3 SAT'ta; kısa vade ilk dönüş için {tf_lbl} T3 ({t3_val:.2f}), teyit için {tf_lbl} EMA34 ({e4_s}) üstü kapanış beklenmeli.")

    if rs4 >= 3.0:
        kv_parca.append(f"10G RS ({rs4:+.1f}%) ile kısa vadede endeksten güçlü ayrışıyor.")
    elif rs4 >= 0.0:
        kv_parca.append(f"10G RS ({rs4:+.1f}%) endekse paralel/hafif pozitif.")
    else:
        kv_parca.append(f"10G RS ({rs4:+.1f}%) ile kısa vadede endeksin gerisinde.")

    rsi4_prev = k.get("_RSI4_PREV")
    rsi4_ema = k.get("_RSI4_EMA")
    if isinstance(rsi4_prev, (int, float)) and np.isfinite(rsi4_prev):
        r4_yon = " ↑" if rsi4 > rsi4_prev else (" ↓" if rsi4 < rsi4_prev else "")
    elif isinstance(rsi4_ema, (int, float)) and np.isfinite(rsi4_ema):
        r4_yon = " ↑" if rsi4 >= rsi4_ema else " ↓"
    else:
        r4_yon = ""
    if rsi4 > 70.0:
        kv_parca.append(f"{tf_lbl} RSI {rsi4:.1f}{r4_yon} aşırı alımda, kısa vadeli kâr satışı riski var (hacim {hx:.1f}x).")
    elif rsi4 < 32.0:
        if hx >= 1.2:
            kv_parca.append(f"{tf_lbl} RSI {rsi4:.1f}{r4_yon} aşırı satım bölgesinde; hacim ({hx:.1f}x) artsa da dönüş mumu teyidi beklenmeli.")
        else:
            kv_parca.append(f"{tf_lbl} RSI {rsi4:.1f}{r4_yon} aşırı satım bölgesinde; tepki potansiyeli olsa da hacim ({hx:.1f}x) ve dönüş mumu teyidi beklenmeli.")
    elif rsi4 >= 50.0 and mc4:
        kv_parca.append(f"MACD pozitif, {tf_lbl} RSI {rsi4:.1f}{r4_yon} sağlıklı momentum bandında (hacim {hx:.1f}x).")
    elif rsi4 < 45.0:
        if hx >= 1.2:
            kv_parca.append(f"{tf_lbl} RSI {rsi4:.1f}{r4_yon} henüz zayıf bölgede; hacim ({hx:.1f}x) desteklese de trend dönüş teyidi beklenmeli.")
        else:
            kv_parca.append(f"{tf_lbl} RSI {rsi4:.1f}{r4_yon} zayıf bölgede; hacim teyidi ({hx:.1f}x) olmadan acele edilmemeli.")
    else:
        kv_parca.append(f"{tf_lbl} RSI {rsi4:.1f}{r4_yon} nötr bölgede, hacim ortalamanın {hx:.1f}x katında.")
    if k.get("_DIV4_VAR"):
        kv_parca.append(f"{tf_lbl} RSI pozitif uyumsuzluk mevcut.")

    # --- ORTA VADE (1G + 1H) YORUMU ---
    w_yesil = bool(k.get("_W_YESIL", False))
    w_ust = bool(k.get("_W_UST", False))
    w_t3_val = k.get("_W_T3_VAL")
    d_t3_val = k.get("_D_T3_VAL")
    d_t3_ok = bool(k.get("D_T3_OK", False))
    e200_ok = bool(k.get("_D_E200_OK", False))
    e200_val = k.get("_D_E200_VAL")
    d_rsi = k.get("_D_RSI")
    d_rsi_yuk = bool(k.get("_D_RSI_YUK", False))
    std_al = bool(k.get("_STD_AL", False))
    e34_pct = float(k.get("E34_UZAK_PCT", 0.0))
    e34_val = float(k.get("D_E34_VAL", 0.0))
    rs1 = float(k.get("RS_1G", 0.0))
    akum = bool(k.get("AKUM_OK", False))
    adx_txt = str(k.get("ADX_DURUM", "—"))
    e200_var = isinstance(e200_val, (int, float)) and not isinstance(e200_val, bool) and np.isfinite(e200_val)
    e200_s = f" ({e200_val:.2f})" if e200_var else ""
    wt3_s = f" ({w_t3_val:.2f})" if (isinstance(w_t3_val, (int, float)) and not isinstance(w_t3_val, bool) and np.isfinite(w_t3_val)) else ""

    w_durum_s = str(k.get("W_DURUM", ""))
    ov_parca = []
    if w_durum_s == "VERİ AZ":
        if e200_ok:
            ov_parca.append(f"Fiyat 1G EMA200{e200_s} üstünde (Haftalık T3 için yeterli veri yok; <15 hafta).")
        elif e200_var:
            ov_parca.append(f"Fiyat 1G EMA200{e200_s} altında (Haftalık T3 için yeterli veri yok; <15 hafta).")
        else:
            ov_parca.append("Yeni halka arz / kısa geçmiş: Haftalık T3 (<15 hafta) ve 1G EMA200 (<150 gün) henüz oluşmamış.")
    elif w_yesil and w_ust and e200_ok:
        ov_parca.append(f"Orta-uzun vadede ana trend güçlü: Haftalık Tillson T3{wt3_s} AL'da ve fiyat 1G EMA200{e200_s} üstünde.")
    elif w_yesil and w_ust and not e200_var:
        ov_parca.append(f"Haftalık Tillson T3{wt3_s} AL'da (1G EMA200 henüz oluşmamış; <150 gün veri).")
    elif w_yesil and w_ust:
        ov_parca.append(f"Haftalık Tillson T3{wt3_s} AL'da olsa da fiyat henüz 1G EMA200{e200_s} altında; orta vadede kademeli izlenmeli.")
    elif (w_yesil or w_ust) and e200_ok:
        ov_parca.append(f"Fiyat 1G EMA200{e200_s} üstünde ve Haftalık T3{wt3_s} dönüş eşiğinde; ana yapı korunuyor.")
    elif e200_ok:
        ov_parca.append(f"1G EMA200{e200_s} üstünde olmasına rağmen Haftalık T3{wt3_s} henüz SAT baskısında.")
    elif not e200_var:
        ov_parca.append(f"Orta vadede Haftalık T3{wt3_s} SAT/dönüş baskısında (1G EMA200 henüz oluşmamış; <150 gün veri).")
    else:
        ov_parca.append(f"Orta vadede ana trend zayıf: Haftalık T3{wt3_s} ve 1G EMA200{e200_s} baskısı sürüyor.")

    if 0.0 <= e34_pct <= 2.5:
        ov_parca.append(f"1G EMA34'e ({e34_val:.2f}) +%{e34_pct:.1f} ile şişmemiş ideal bölgede.")
    elif 2.5 < e34_pct <= 6.5:
        ov_parca.append(f"1G EMA34'ün ({e34_val:.2f}) +%{e34_pct:.1f} üstünde, geri çekilmeler kademeli takip edilebilir.")
    elif e34_pct > 6.5:
        ov_parca.append(f"1G EMA34'ten ({e34_val:.2f}) +%{e34_pct:.1f} açılmış (şişmiş); yeni giriş için düzeltme beklenmeli.")
    else:
        if isinstance(d_t3_val, (int, float)) and f_now < d_t3_val:
            ov_parca.append(
                f"1G EMA34 ({e34_val:.2f}) altında ({e34_pct:.1f}%); günlük ilk dönüş için 1G T3 ({d_t3_val:.2f}), "
                f"orta vade teyit için 1G EMA34 ({e34_val:.2f}) üstü günlük kapanış beklenmeli."
            )
        elif isinstance(d_t3_val, (int, float)) and d_t3_ok:
            ov_parca.append(
                f"Günlük T3 ({d_t3_val:.2f}) AL'a dönmüş olsa da 1G EMA34 ({e34_val:.2f}) altında ({e34_pct:.1f}%); "
                f"orta vade teyit için 1G EMA34 üstü günlük kapanış beklenmeli."
            )
        elif isinstance(d_t3_val, (int, float)):
            ov_parca.append(
                f"Fiyat 1G T3 ({d_t3_val:.2f}) üstüne çıksa da T3 eğimi henüz yeşile dönmedi ve 1G EMA34 ({e34_val:.2f}) altında ({e34_pct:.1f}%); "
                f"orta vade teyit için 1G EMA34 üstü günlük kapanış beklenmeli."
            )
        else:
            ov_parca.append(f"1G EMA34 ({e34_val:.2f}) altında ({e34_pct:.1f}%); orta vade teyit için bu seviye üstü günlük kapanış beklenmeli.")

    if isinstance(d_rsi, (int, float)):
        dr_ok = " ↑" if d_rsi_yuk else " ↓"
        if d_rsi > 70.0:
            ov_parca.append(f"1G RSI {d_rsi:.1f}{dr_ok} aşırı alım bölgesinde (düzeltme riski).")
        elif d_rsi >= 52.0:
            ov_parca.append(f"1G RSI {d_rsi:.1f}{dr_ok} güçlü alıcı bölgesinde.")
        elif d_rsi < 32.0:
            ov_parca.append(f"1G RSI {d_rsi:.1f}{dr_ok} aşırı satım bölgesinde (tepki adayı, teyit gerekli).")
        elif d_rsi < 45.0:
            ov_parca.append(f"1G RSI {d_rsi:.1f}{dr_ok} satıcı baskılı zayıf bölgede.")
        else:
            ov_parca.append(f"1G RSI {d_rsi:.1f}{dr_ok} nötr/denge bölgesinde.")
    if k.get("_DIV1D_VAR"):
        ov_parca.append("1G RSI pozitif uyumsuzluk mevcut.")

    ek_not = []
    if std_al:
        ek_not.append("1G Supertrend AL")
    else:
        ek_not.append("1G Supertrend SAT")
    ek_not.append(f"1A RS {rs1:+.1f}%")
    if akum:
        ek_not.append("kurumsal akümülasyon pozitif")
    ek_not.append(f"ADX {adx_txt}")
    ov_parca.append(" · ".join(ek_not) + ".")

    # Kisa Vade (4S) ve Orta Vade (1G+1H) 0-100 gorsel guc skorlari
    kv_sk = 0
    if st4:
        kv_sk += 26
    if t3_4:
        kv_sk += 22
    if e4_ust:
        kv_sk += 20
    if mc4:
        kv_sk += 12
    kv_sk += 10 if (50.0 <= rsi4 <= 68.0) else (5 if (45.0 <= rsi4 < 50.0 or rsi4 > 68.0) else (2 if rsi4 >= 32.0 else 0))
    kv_sk += 10 if rs4 >= 3.0 else (6 if rs4 >= 0.0 else (2 if rs4 >= -3.0 else 0))
    kv_sk = int(max(0, min(100, kv_sk)))

    ov_sk = 0
    if w_yesil and w_ust:
        ov_sk += 26
    elif w_yesil or w_ust:
        ov_sk += 13
    if e200_ok:
        ov_sk += 20
    if e34_pct >= 0.0:
        ov_sk += 20 if e34_pct <= 2.5 else (18 if e34_pct <= 6.5 else 8)
    if std_al:
        ov_sk += 14
    if isinstance(d_rsi, (int, float)):
        ov_sk += 10 if (52.0 <= d_rsi <= 68.0) else (6 if (45.0 <= d_rsi < 52.0 or d_rsi > 68.0) else (2 if d_rsi >= 32.0 else 0))
    ov_sk += 10 if rs1 >= 3.0 else (6 if rs1 >= 0.0 else (2 if rs1 >= -3.0 else 0))
    ov_sk = int(max(0, min(100, ov_sk)))

    return " ".join(kv_parca), " ".join(ov_parca), kv_parca, ov_parca, kv_sk, ov_sk


def _temiz_sayi(v, dec: int = 2):
    try:
        fv = float(v)
        if np.isfinite(fv):
            return round(fv, dec)
    except Exception:
        pass
    return None


def tum_bist_analiz_json_olustur(
    bist_hisseler: list,
    birlesik_map: dict,
    ilk10_list: list,
    analiz_cache: dict,
    skor_verisi: dict,
    df_1d_cache: dict,
    df_4h_elenen_cache: dict,
    global_filtre_not: dict,
    sektor_map: dict,
    fiyat_15m_map: dict,
    tv_fiyat_map: dict,
    xu100_info: dict,
    xu100_20b: float,
    malibaba_set: set,
    kapanis_modu: bool,
    tr_time: str,
    yol: str = "_site/analiz.json",
) -> int:
    """Tum BIST (~621) hisselerini PRO v5 motoruyla analiz edip Hisse Rontgeni arama motoru icin analiz.json uretir."""
    ilk10_durum_map = {x["SEMBOL"]: ("ILK10_HAZIR" if x.get("DURUM_KOD") == "HAZIR" else "ILK10_IZLEME") for x in ilk10_list}
    items = {}

    for sym in bist_hisseler:
        try:
            df_d = df_1d_cache.get(sym)
            if df_d is None or len(df_d) < 40:
                continue

            cached = analiz_cache.get(sym)
            if cached is not None:
                kayit, hard_veto = cached
            else:
                m = skor_verisi.get(sym)
                if m is None and sym in df_4h_elenen_cache:
                    m = _hazirla_4s_skor_metrik(df_4h_elenen_cache[sym], xu100_20b, kapanis_modu=kapanis_modu)
                if m is None:
                    m = _fallback_1g_skor_metrik(df_d, xu100_20b)
                if m is None:
                    continue

                xm = birlesik_map.get(sym)
                if xm:
                    it_stub = dict(xm)
                else:
                    tv_i = tv_fiyat_map.get(sym) if isinstance(tv_fiyat_map, dict) else None
                    f_son = float(tv_i["fiyat"]) if (tv_i and tv_i.get("fiyat")) else float(df_d["Close"].iloc[-1])
                    it_stub = {
                        "SEMBOL": sym,
                        "FIYAT": round(f_son, 2),
                        "MUM": tr_time,
                        "GRUPLAR": [],
                        "GRUP_STR": "",
                        "AILELER": [],
                        "AILE_STR": "",
                        "STRATEJILER": [],
                        "SEKTOR": sektor_map.get(sym, ""),
                    }

                res = _pro_v5_tek_hisse_analiz(
                    sym=sym,
                    it=it_stub,
                    m=m,
                    df_d=df_d,
                    fiyat_15m_map=fiyat_15m_map,
                    xu100_info=xu100_info,
                    kapanis_modu=kapanis_modu,
                    mb_set=malibaba_set,
                    tv_fiyat_map=tv_fiyat_map,
                )
                if res is None:
                    continue
                kayit, hard_veto, _, _ = res
        except Exception as _sym_err:
            print(f"   [RONTGEN UYARI] {sym} atlandi: {_sym_err}")
            continue

        kv_yorum, ov_yorum, kv_bullets, ov_bullets, kv_skor, ov_skor = _kisa_orta_vade_yorum_uret(kayit)
        taramada_mi = bool(kayit.get("STRATEJILER"))
        g_not = global_filtre_not.get(sym, "")
        if sym in ilk10_durum_map:
            r_durum = ilk10_durum_map[sym]
        elif g_not:
            r_durum = "GLOBAL_DISI"
        elif taramada_mi and hard_veto is not None:
            r_durum = "VETOLU"
        elif taramada_mi:
            r_durum = "TARAMADA"
        else:
            r_durum = "TARAMA_DISI"

        v_not = g_not if g_not else str(kayit.get("VETO_NOT", "")).strip()
        if r_durum == "TARAMA_DISI":
            if not v_not:
                v_not = "Bugün aktif tarama sinyali üretmedi (yalnızca anlık PRO v5 röntgen analizi)."
            elif "tarama sinyali" not in v_not.lower():
                v_not = f"{v_not} · Bugün aktif tarama sinyali yok"

        sr = kayit.get("SR", {})
        sr_out = {}
        for sk_k in ("d1", "d2", "r1", "r2"):
            lv = sr.get(sk_k)
            if isinstance(lv, dict) and lv.get("fiyat") is not None:
                sr_out[sk_k] = {
                    "f": _temiz_sayi(lv["fiyat"], 2),
                    "p": _temiz_sayi(lv["pct"], 1),
                    "k": str(lv.get("kaynak", "")),
                }

        items[sym] = {
            "s": sym,
            "sec": str(sektor_map.get(sym, "")),
            "p": int(kayit["SKOR"]),
            "d": str(kayit["DERECE"]),
            "dk": r_durum,
            "sk": str(kayit["SKOR_KIRILIM"]),
            "f": _temiz_sayi(kayit["FIYAT"], 2),
            "gp": _temiz_sayi(kayit.get("GUNLUK_PCT"), 2),
            "e34p": _temiz_sayi(kayit["E34_UZAK_PCT"], 2),
            "e34v": _temiz_sayi(kayit["D_E34_VAL"], 2),
            "e200v": _temiz_sayi(kayit.get("_D_E200_VAL"), 2),
            "wt3v": _temiz_sayi(kayit.get("_W_T3_VAL"), 2),
            "we34v": _temiz_sayi(kayit.get("_W_E34_VAL"), 2),
            "mp": _temiz_sayi(kayit.get("MAJOR_PUSULA"), 2),
            "h52": _temiz_sayi(kayit.get("H52_VAL"), 2),
            "l52": _temiz_sayi(kayit.get("L52_VAL"), 2),
            "t1": _temiz_sayi(kayit.get("T1_FIYAT"), 2),
            "e34d": str(kayit["D_E34_DURUM"]),
            "e200": str(kayit["D_E200_TAG"]),
            "w": str(kayit["W_DURUM"]),
            "st": str(kayit["ST_DURUM"]),
            "t3": str(kayit["T3_DURUM"]),
            "t3v": _temiz_sayi(kayit.get("T3"), 2),
            "e4": str(kayit["EMA34_DURUM"]),
            "e4v": _temiz_sayi(kayit.get("EMA34"), 2),
            "mc": str(kayit["MACD_DURUM"]),
            "atr": _temiz_sayi(kayit["ATR_PCT"], 1),
            "adx": str(kayit["ADX_DURUM"]),
            "aa": _temiz_sayi(kayit["ALIM_ALT"], 2),
            "au": _temiz_sayi(kayit["ALIM_UST"], 2),
            "gd": str(kayit["GIRIS_DURUM"]),
            "sp": _temiz_sayi(kayit["STOP_FIYAT"], 2),
            "sy": _temiz_sayi(kayit["STOP_YUZDE"], 1),
            "hp": _temiz_sayi(kayit["HEDEF_FIYAT"], 2),
            "hy": _temiz_sayi(kayit["HEDEF_YUZDE"], 1),
            "rr": _temiz_sayi(kayit["RR"], 1),
            "rsi": _temiz_sayi(kayit["RSI"], 1),
            "drsi": _temiz_sayi(kayit.get("_D_RSI"), 1),
            "hx": _temiz_sayi(kayit["HACIM_X"], 1),
            "hm": _temiz_sayi(kayit["HACIM_M"], 1),
            "mc20": _temiz_sayi(kayit.get("MEDYAN_CIRO_M", 0.0), 1),
            "ak": bool(kayit.get("AKUM_OK", False)),
            "rs": _temiz_sayi(kayit["RS_FARK"], 1),
            "rs1": _temiz_sayi(kayit["RS_1G"], 1),
            "rs4": _temiz_sayi(kayit["RS_4S"], 1),
            "sr": sr_out,
            "tr": list(kayit.get("STRATEJILER", [])),
            "al": list(kayit.get("AILELER", [])),
            "vn": v_not,
            "fb1g": bool(kayit.get("_IS_FALLBACK_1G", False)),
            "oz": str(kayit.get("OZET_STR", "")),
            "og": list(kayit.get("OZET_GUC", [])),
            "orisk": list(kayit.get("OZET_RISK", [])),
            "art": list(kayit.get("ARTILAR", [])),
            "uy": list(kayit.get("UYARILAR", [])),
            "viz": {
                "ks": kv_skor,
                "os": ov_skor,
                "k": [
                    1 if kayit.get("_ST4_AL") else 0,
                    1 if kayit.get("_T3_4_OK") else 0,
                    1 if kayit.get("_E34_4_UST") else 0,
                    1 if kayit.get("_MACD4_OK") else 0,
                ],
                "o": [
                    2 if (kayit.get("_W_YESIL") and kayit.get("_W_UST")) else (1 if (kayit.get("_W_YESIL") or kayit.get("_W_UST")) else 0),
                    1 if kayit.get("_D_E200_OK") else 0,
                    1 if kayit.get("_E34_D_OK") else 0,
                    1 if kayit.get("_STD_AL") else 0,
                ],
                "sc": [
                    int(kayit.get("_S_TREND", 0)),
                    int(kayit.get("_S_GIRIS", 0)),
                    int(kayit.get("_S_PARA", 0)),
                    int(kayit.get("_DIV_BONUS", 0)),
                    int(kayit.get("_CEZA", 0)),
                ],
                "kb": kv_bullets,
                "ob": ov_bullets,
            },
        }

    os.makedirs(os.path.dirname(yol) or ".", exist_ok=True)
    payload = {
        "updated_at": tr_time,
        "count": len(items),
        "bist100_rejim": str(xu100_info.get("rejim", "")),
        "bist100_skor": int(xu100_info.get("skor", 50)),
        "items": items,
    }
    with open(yol, "w", encoding="utf-8") as f:
        json.dump(payload, f, ensure_ascii=False, separators=(",", ":"), allow_nan=False)
    return len(items)


def build_full_html(
    ana_df, ek_df, dk_results, dk_multi, td_sonuclar, ilk10_list,
    veto_ozet, veto_adaylar, xu100_info, breadth, sicak_sektorler, sektor_map,
    yeni_girenler, taramadan_dusenler, fiyat_15m_map,
    td_ok_1d, td_ok_1w, tamamlanan_gun, toplam_hisse, elenen_aylik_30, elenen_likidite,
    tr_time, gecen_sure, xu100_20b, xu100_fiyat, xu100_gunluk,
    seans_durum, kaynak_kod, kapsama, hafta_ici_gecici,
    sektor_rs_map=None, dusen_panel_harita=None,
    malibaba_df=None, pusu_pullback=None, pusu_r1=None, tv_fiyat_map=None,
    pusu_tetik_bugun_set=None,
):
    yeni_set = set(yeni_girenler)
    sektor_rs_map = sektor_rs_map if isinstance(sektor_rs_map, dict) else {}
    dusen_panel_harita = dusen_panel_harita if isinstance(dusen_panel_harita, dict) else {}
    malibaba_df = malibaba_df if (malibaba_df is not None and isinstance(malibaba_df, pd.DataFrame)) else pd.DataFrame()
    ilk10_list = ilk10_list if isinstance(ilk10_list, list) else []
    pusu_pullback = pusu_pullback if isinstance(pusu_pullback, list) else []
    pusu_r1 = pusu_r1 if isinstance(pusu_r1, list) else []
    tv_fiyat_map = tv_fiyat_map if isinstance(tv_fiyat_map, dict) else {}
    pusu_tetik_set = set(pusu_tetik_bugun_set) if pusu_tetik_bugun_set else set()

    def _rr_bar_html(stop_f, guncel_f, hedef_f) -> str:
        try:
            sf, gf, hf = float(stop_f), float(guncel_f), float(hedef_f)
        except Exception:
            return ""
        if not all(np.isfinite(v) and v > 0 for v in (sf, gf, hf)) or hf <= sf:
            return ""
        pos = max(0.0, min(100.0, (gf - sf) / (hf - sf) * 100.0))
        if pos < 25.0:
            clr = "#fb7185"
        elif pos > 70.0:
            clr = "#34d399"
        else:
            clr = "#22d3ee"
        tip = f"Stop {sf:.2f} · Güncel {gf:.2f} (%{pos:.0f} yol) · Hedef {hf:.2f}"
        return (
            f'<div class="rr-bar-wrap" title="{tip}">'
            f'<span class="rr-lbl rr-stop">Stop {sf:.2f}</span>'
            f'<div class="rr-track">'
            f'<div class="rr-fill" style="width:{pos:.1f}%;background:{clr};"></div>'
            f'<div class="rr-dot" style="left:{pos:.1f}%;background:{clr};"></div>'
            f'</div>'
            f'<span class="rr-lbl rr-tgt">Hedef {hf:.2f}</span>'
            f'</div>'
        )

    def yeni_rozet(sym: str) -> str:
        return ' <span class="badge-new">🆕 YENİ</span>' if sym in yeni_set else ""

    def fmt_n(val, spec: str = ".2f", prefix: str = "", suffix: str = "") -> str:
        try:
            f_v = float(val)
            if not np.isfinite(f_v):
                return "—"
            return f"{prefix}{format(f_v, spec)}{suffix}"
        except Exception:
            return "—"

    def sektor_etiket(sym: str) -> str:
        sk = sektor_map.get(sym, "")
        return f'<span class="sec-tag">{html.escape(str(sk), quote=True)}</span>' if sk else ""

    def sym_price_pill(sym: str, fallback_fiyat=None, fallback_pct=None) -> str:
        f_v = None
        gp_v = None
        f15 = fiyat_15m_map.get(sym) if isinstance(fiyat_15m_map, dict) else None
        if f15:
            if isinstance(f15.get("fiyat"), (int, float)) and np.isfinite(f15["fiyat"]) and f15["fiyat"] > 0:
                f_v = float(f15["fiyat"])
            if isinstance(f15.get("gunluk_pct"), (int, float)) and np.isfinite(f15["gunluk_pct"]):
                gp_v = float(f15["gunluk_pct"])
        tv_it_p = tv_fiyat_map.get(sym)
        if tv_it_p:
            if f_v is None and isinstance(tv_it_p.get("fiyat"), (int, float)) and np.isfinite(tv_it_p["fiyat"]) and tv_it_p["fiyat"] > 0:
                f_v = float(tv_it_p["fiyat"])
            if gp_v is None and isinstance(tv_it_p.get("gunluk_pct"), (int, float)) and np.isfinite(tv_it_p["gunluk_pct"]):
                gp_v = float(tv_it_p["gunluk_pct"])
        if f_v is None and fallback_fiyat is not None:
            try:
                fb_f = float(fallback_fiyat)
                if np.isfinite(fb_f) and fb_f > 0:
                    f_v = fb_f
            except Exception:
                pass
        if gp_v is None and fallback_pct is not None:
            try:
                fb_p = float(fallback_pct)
                if np.isfinite(fb_p):
                    gp_v = fb_p
            except Exception:
                pass
        if gp_v is None:
            return ""
        if abs(gp_v) < 0.005:
            cls = "sym-px"
            txt = "0.00%"
        elif gp_v > 0:
            cls = "sym-px up"
            txt = f"+{gp_v:.2f}%"
        else:
            cls = "sym-px dn"
            txt = f"{gp_v:.2f}%"
        tip = f"Günlük değişim · Güncel: {f_v:.2f} ₺" if f_v is not None else "Günlük değişim"
        return f' <span class="{cls}" title="{tip}">{txt}</span>'

    def sr_etiket_fmt(lv: dict, endeks_mi: bool = False) -> str:
        if not lv:
            return "—"
        f_txt = f"{lv['fiyat']:,.0f}".replace(",", ".") if endeks_mi else f"{lv['fiyat']:.2f}"
        return f"<b>{f_txt}</b> <span class='sr-sub'>({lv['pct']:+.1f}% · {lv['kaynak']})</span>"

    def _kisa_zaman(z_str: str) -> str:
        if not z_str:
            return ""
        if len(z_str) >= 16 and z_str[:10] != tr_time[:10]:
            return f"{z_str[:5]} {z_str[-5:]}"
        return z_str[-5:]

    def fiyat_15m_html(sym: str, tarama_fiyat: float, tarama_saat: str = "") -> str:
        f15 = fiyat_15m_map.get(sym)
        saat_kisa = _kisa_zaman(tarama_saat)
        saat_h = f" <span class='sub-t' title='Tarama: {tarama_saat}'>{saat_kisa}</span>" if saat_kisa else ""
        f_canli = f15["fiyat"] if (f15 and f15.get("fiyat")) else tarama_fiyat
        gp = f15.get("gunluk_pct") if f15 else None
        kyn = f15.get("kaynak", "TV") if f15 else "TV"
        s_veri = f15.get("saat", "") if f15 else ""
        g_tip = f"{'TV gecikmeli/kapanış' if kyn == 'TV' else 'Yahoo 15m'} ({s_veri})" if s_veri else "Güncel fiyat"
        pct_html = ""
        if isinstance(gp, (int, float)) and np.isfinite(gp):
            gp_r = round(float(gp), 2)
            gp_cls = "dist-pos" if gp_r > 0 else ("dist-neg" if gp_r < 0 else "dist-flat")
            pct_html = f' <span class="{gp_cls}">(Gün: {gp_r:+.2f}%)</span>'
        return (
            f"<span class='mono' title='Tarama zamanı: {tarama_saat}'>{tarama_fiyat:.2f} ₺</span>{saat_h}"
            f"<div class='sub' title='{g_tip}'>Güncel: <span class='mono' style='color:#e4e4e7;'>{f_canli:.2f} ₺</span>{pct_html}</div>"
        )

    # BIST 100 Modern Röntgen-Tarzı Karar Özeti, 3 Sütun Puan & Piyasa Genişliği Barları
    xu_rk = xu100_info.get("rejim_kod", "BEKLEMEDE")
    xu_oz_cls = "oz-ok" if xu_rk == "GUCLU" else ("oz-bad" if xu_rk == "ZAYIF" else "oz-warn")
    xu_oz_txt = html.escape(str(xu100_info.get("oz") or xu100_info.get("yorum") or ""), quote=True)
    xu_og_list = list(xu100_info.get("og", []))
    xu_orisk_list = list(xu100_info.get("orisk", []))
    xu_og_h = (
        '<div class="oz-chips">'
        + "".join(f'<span class="oz-chip">✓ {html.escape(str(g), quote=True)}</span>' for g in xu_og_list)
        + '</div>'
        if xu_og_list else ""
    )
    xu_orisk_h = (
        f'<div class="oz-risk">⚠️ <b>Baskı / Risk:</b> {html.escape(" · ".join(xu_orisk_list), quote=True)}</div>'
        if xu_orisk_list else ""
    )
    xu_oz_card_html = (
        f'<div class="oz-card {xu_oz_cls}">'
        f'<div class="oz-ttl">💡 BIST 100 PİYASA KARAR ÖZETİ · {html.escape(str(xu100_info.get("rejim", "")), quote=True)}</div>'
        f'<div class="oz-main">{xu_oz_txt}</div>'
        f'{xu_og_h}{xu_orisk_h}'
        f'</div>'
    )

    xu_sc = xu100_info.get("sc") or [0, 0, 0]
    xu_sc_tr = int(xu_sc[0]) if len(xu_sc) > 0 else 0
    xu_sc_mo = int(xu_sc[1]) if len(xu_sc) > 1 else 0
    xu_sc_gu = int(xu_sc[2]) if len(xu_sc) > 2 else 0
    xu_pil_html = (
        '<div class="rg-pillars">'
        f'<div class="rg-pil"><div class="rg-pil-top"><span>🧭 Trend &amp; Yapı (1H T3 · EMA200)</span><b>{xu_sc_tr}/36</b></div><div class="rg-pil-bar"><div class="rg-pil-fill" style="width:{min(100, round(xu_sc_tr / 36 * 100))}%;background:#22d3ee;"></div></div></div>'
        f'<div class="rg-pil"><div class="rg-pil-top"><span>⚡ Günlük Momentum (E34 · ST · MACD)</span><b>{xu_sc_mo}/46</b></div><div class="rg-pil-bar"><div class="rg-pil-fill" style="width:{min(100, round(xu_sc_mo / 46 * 100))}%;background:#10b981;"></div></div></div>'
        f'<div class="rg-pil"><div class="rg-pil-top"><span>📊 Güç &amp; RSI (RSI · ADX/DI)</span><b>{xu_sc_gu}/18</b></div><div class="rg-pil-bar"><div class="rg-pil-fill" style="width:{min(100, round(xu_sc_gu / 18 * 100))}%;background:#a855f7;"></div></div></div>'
        '</div>'
    )

    # BIST Piyasa Genisligi (Market Breadth) & Sicak Sektorler HTML
    b_top = breadth.get("toplam", 0)
    b_yuk = breadth.get("yukselen", 0)
    b_dus = breadth.get("dusen", 0)
    b_e34_pct = round(breadth["ema34_ustu"] / breadth["ema34_n"] * 100.0) if breadth.get("ema34_n", 0) > 0 else 0
    b_st_pct = round(breadth["st_al"] / breadth["st_n"] * 100.0) if breadth.get("st_n", 0) > 0 else 0
    b_yuk_pct = round(b_yuk / max(1, b_yuk + b_dus) * 100.0) if (b_yuk + b_dus) > 0 else 50
    e34_clr = "#34d399" if b_e34_pct >= 55 else ("#fbbf24" if b_e34_pct >= 30 else "#fb7185")
    st_clr = "#34d399" if b_st_pct >= 55 else ("#fbbf24" if b_st_pct >= 30 else "#fb7185")
    yuk_clr = "#34d399" if b_yuk_pct >= 55 else ("#fbbf24" if b_yuk_pct >= 42 else "#fb7185")

    breadth_inline_html = ""
    breadth_bars_html = ""
    sektor_bolum_html = ""
    if b_top > 0:
        sektor_chip_list = []
        for ad, cnt in sicak_sektorler:
            rs_ek = ""
            if ad in sektor_rs_map:
                rs_v = sektor_rs_map[ad]
                rs_cls = "dist-pos" if rs_v > 0 else ("dist-neg" if rs_v < 0 else "dist-flat")
                rs_ek = f' <span class="{rs_cls}" style="font-size:10.5px;margin-left:3px;">{rs_v:+.1f}%</span>'
            sektor_chip_list.append(f'<span class="sec-pill">{html.escape(str(ad), quote=True)} <b>{cnt}</b>{rs_ek}</span>')
        sektor_chips = "".join(sektor_chip_list)
        if sektor_chips:
            rs_vals_sek = [sektor_rs_map[ad] for ad, _ in sicak_sektorler if ad in sektor_rs_map]
            sek_baslik = "📊 Taramada Öne Çıkan Sektörler:" if (rs_vals_sek and all(v < 0 for v in rs_vals_sek)) else "🔥 Sıcak Sektörler:"
            sektor_bolum_html = f'<div class="mkt-breadth"><div class="mkt-sec-row"><span class="mkt-blbl">{sek_baslik}</span> {sektor_chips}</div></div>'
        breadth_inline_html = (
            f'<div class="mkt-mini-stats" title="BIST Nabzı ({b_top} Hisse)">'
            f'<span class="m-chip"><b class="dist-pos">{b_yuk}▲</b><span style="opacity:.4;margin:0 2px;">/</span><b class="dist-neg">{b_dus}▼</b></span>'
            f'<span class="m-chip">EMA34 <b class="mono" style="color:{e34_clr};">%{b_e34_pct}</b></span>'
            f'<span class="m-chip">ST <b class="mono" style="color:{st_clr};">%{b_st_pct}</b></span>'
            f'</div>'
        )
        breadth_bars_html = (
            '<div class="rg-pillars" style="margin-top:6px;">'
            f'<div class="rg-pil"><div class="rg-pil-top"><span>📈 Yükselen / Düşen ({b_top} Hisse)</span><b><span style="color:#34d399;">{b_yuk}▲</span> / <span style="color:#fb7185;">{b_dus}▼</span></b></div><div class="rg-pil-bar"><div class="rg-pil-fill" style="width:{b_yuk_pct}%;background:{yuk_clr};"></div></div></div>'
            f'<div class="rg-pil"><div class="rg-pil-top"><span>📊 1G EMA34 Üstü Hisseler</span><b style="color:{e34_clr};">%{b_e34_pct}</b></div><div class="rg-pil-bar"><div class="rg-pil-fill" style="width:{b_e34_pct}%;background:{e34_clr};"></div></div></div>'
            f'<div class="rg-pil"><div class="rg-pil-top"><span>🛡️ 1G Supertrend AL Oranı</span><b style="color:{st_clr};">%{b_st_pct}</b></div><div class="rg-pil-bar"><div class="rg-pil-fill" style="width:{b_st_pct}%;background:{st_clr};"></div></div></div>'
            '</div>'
        )
    xu100_rg_json = json.dumps(xu100_info.get("rg"), ensure_ascii=False)

    # Yeni Girenler & Taramadan Dusenler bandi
    delta_html = ""
    if yeni_girenler or taramadan_dusenler:
        yeni_chips = "".join(
            f'<span class="delta-chip delta-in">{make_tv_link(s, "D", "sym-link")}{sym_price_pill(s)}</span>'
            for s in yeni_girenler[:18]
        )
        yeni_part = (
            f'<div class="delta-line"><span class="delta-lbl" style="color:#34d399;">🆕 Son Taramada Yeni Girenler ({len(yeni_girenler)}):</span><div class="delta-chips">{yeni_chips}</div></div>'
            if yeni_girenler else ""
        )
        dusen_part = ""
        if taramadan_dusenler:
            d_items = []
            for s in taramadan_dusenler[:30]:
                p_not = dusen_panel_harita.get(s, "")
                p_html = f' <span style="color:#71717a;font-size:11px;">({html.escape(p_not, quote=True)})</span>' if p_not else ""
                d_items.append(f'<a href="https://tr.tradingview.com/chart/?symbol=BIST:{s}&interval=D" target="_blank" rel="noopener noreferrer" class="drop-link">{s}</a>{sym_price_pill(s)}{p_html}')
            d_list = " · ".join(d_items)
            dusen_part = f"""
            <details class="drop-details">
              <summary>❌ Önceki Taramadan Düşenler ({len(taramadan_dusenler)} hisse) — görmek için tıkla</summary>
              <div class="drop-list">{d_list}</div>
            </details>"""
        delta_html = f'<section class="delta-bar">{yeni_part}{dusen_part}</section>'

    # 0) BİRLEŞİK AÇILIR-KAPANIR TABLO: FATHERPRO İLK10 (PRO v5)
    aile_rozet_map = {
        "DİP & TD": '<span class="badge b-div">🧲 DİP &amp; TD</span>',
        "SIKIŞMA": '<span class="badge b-ema">💣 SIKIŞMA</span>',
        "KIRILIM": '<span class="badge b-sqz">📊 KIRILIM</span>',
        "TREND & RS": '<span class="badge b-pb">🚀 TREND &amp; RS</span>',
        "MALİBABA": '<span class="badge b-lime">🔥 MALİBABA</span>',
    }
    ilk10_n = len(ilk10_list)
    ilk10_hazir_n = sum(1 for x in ilk10_list if x.get("DURUM_KOD") == "HAZIR")
    ilk10_izle_n = ilk10_n - ilk10_hazir_n
    ilk10_sym_set = {x["SEMBOL"] for x in ilk10_list}
    i10_rows = ""
    if ilk10_n > 0:
        for idx_i, it in enumerate(ilk10_list, start=1):
            sym_i = it["SEMBOL"]
            aileler = it.get("AILELER", [])
            a_pills = " ".join(aile_rozet_map.get(a, f'<span class="badge b-dip">{a}</span>') for a in aileler)
            hazir_mi = it.get("DURUM_KOD") == "HAZIR"
            dur_badge = (
                '<span class="badge b-pb">🟢 ALIM HAZIR</span>'
                if hazir_mi
                else '<span class="badge b-gold">🟡 İZLEME</span>'
            )
            sk_v = int(it.get("SKOR", 0))
            if sk_v >= 75:
                sk_clr, sk_cls = "#a3e635", "b-lime"
            elif sk_v >= 70:
                sk_clr, sk_cls = "#22d3ee", "b-dip"
            else:
                sk_clr, sk_cls = "#fbbf24", "b-gold"
            sk_short = "A+" if sk_v >= 80 else ("A" if sk_v >= 70 else "B")
            e34_pct = float(it.get("E34_UZAK_PCT", 0.0))
            e34_clr = "#34d399" if 0.0 <= e34_pct <= 2.5 else ("#fbbf24" if e34_pct <= 4.0 else "#fb7185")
            akum_ek = " · Aküm✓" if it.get("AKUM_OK") else ""
            sr_i = it.get("SR", {})
            sr_strip_h = ""
            if sr_i.get("d1") or sr_i.get("r1"):
                sr_strip_h = f"""
                <div class="sr-strip t5-sr" style="margin-top:8px;margin-bottom:8px;">
                  <div class="sr-pill sr-sup"><span class="sr-lbl">🟢 D1</span> {sr_etiket_fmt(sr_i.get('d1'))}</div>
                  <div class="sr-pill sr-sup"><span class="sr-lbl">🟢 D2</span> {sr_etiket_fmt(sr_i.get('d2'))}</div>
                  <div class="sr-pill sr-res"><span class="sr-lbl">🔴 R1</span> {sr_etiket_fmt(sr_i.get('r1'))}</div>
                  <div class="sr-pill sr-res"><span class="sr-lbl">🔴 R2</span> {sr_etiket_fmt(sr_i.get('r2'))}</div>
                </div>"""
            uy_list = list(it.get("UYARILAR", []))
            v_not = str(it.get("VETO_NOT", "")).strip()
            izle_alt_h = ""
            if (not hazir_mi) and v_not:
                if "R1 Kırılımı Bekle" in v_not:
                    r1_lv = sr_i.get("r1")
                    kisa_v = f"🧱 R1: {float(r1_lv['fiyat']):.2f}" if (isinstance(r1_lv, dict) and r1_lv.get("fiyat") is not None) else "🧱 R1 Bekle"
                elif "Yarı-Sığ" in v_not:
                    kisa_v = "💧 Yarı-Sığ (½ Poz)"
                elif "ST SAT" in v_not:
                    kisa_v = "🛡️ 4S+1G ST SAT"
                elif "Endeks Savunma" in v_not:
                    kisa_v = "🛡️ Savunma"
                elif "Düşük Skor" in v_not:
                    kisa_v = "📉 Düşük Skor"
                else:
                    kisa_v = v_not[:24]
                izle_alt_h = f'<div class="sub" style="color:#fcd34d;margin-top:3px;font-weight:600;" title="{html.escape(v_not, quote=True)}">{html.escape(kisa_v, quote=True)}</div>'
            ozet_txt = str(it.get("OZET_STR", "")).strip() or " · ".join(it.get("ARTILAR", [])) or "Çoklu zaman dilimi dengeli görünüm"
            arti_str = html.escape(ozet_txt, quote=True)
            oz_guc_list = list(it.get("OZET_GUC", []))
            oz_risk_list = list(it.get("OZET_RISK", []))
            if not oz_risk_list:
                if v_not:
                    oz_risk_list.append(v_not)
                oz_risk_list.extend(uy_list)
            oz_guc_h = (
                '<div class="oz-chips">'
                + "".join(f'<span class="oz-chip">✓ {html.escape(str(g), quote=True)}</span>' for g in oz_guc_list)
                + '</div>'
                if oz_guc_list else ""
            )
            oz_risk_h = (
                f'<div class="oz-risk">⚠️ <b>Şart / Risk:</b> {html.escape(" · ".join(oz_risk_list), quote=True)}</div>'
                if oz_risk_list else ""
            )
            oz_card_cls = "oz-ok" if hazir_mi else "oz-warn"
            oz_card_html = (
                f'<div class="oz-card {oz_card_cls}">'
                f'<div class="oz-ttl">💡 YATIRIMCI KARAR ÖZETİ</div>'
                f'<div class="oz-main">{arti_str}</div>'
                f'{oz_guc_h}{oz_risk_h}'
                f'</div>'
            )
            st_kisa_str = html.escape(" · ".join(it.get("STRATEJILER", [])), quote=True)
            st_satir_h = f'<div class="sub" style="color:#94a3b8;margin-top:3px;line-height:1.35;">{st_kisa_str}</div>' if st_kisa_str else ""
            rr_i10_clr = "#34d399" if float(it["RR"]) >= 2.0 else ("#fbbf24" if float(it["RR"]) >= 1.5 else "#fb7185")
            p52_v = it.get("P52")
            p52_h = ""
            if isinstance(p52_v, (int, float)) and not isinstance(p52_v, bool) and np.isfinite(p52_v):
                p52_i = int(p52_v)
                p52_clr = "#34d399" if p52_i <= 40 else ("#fbbf24" if p52_i >= 85 else "#94a3b8")
                p52_tip = "52H Dipten Kalkış" if p52_i <= 40 else ("52H Zirve Bölgesi (Dikkat)" if p52_i >= 85 else "52H Orta Bant")
                p52_h = f' <span class="p52-chip" style="color:{p52_clr};" title="{p52_tip}">52H %{p52_i}</span>'
            i10_rows += f"""
            <tr class="acc-row{' row-gold' if hazir_mi else ''}" data-sym="{sym_i}" onclick="toggleIlk10(event,'{sym_i}')">
              <td class="sub">{idx_i}</td>
              <td><div class="sym-top-row">{make_tv_link(sym_i, 'D', 'sym-link')}{sym_price_pill(sym_i, float(it['FIYAT']), it.get('GUNLUK_PCT'))}{yeni_rozet(sym_i)}</div><div class="sub i10-sub-meta"><span style="color:{e34_clr};font-weight:700;">E34 {e34_pct:+.1f}%</span>{p52_h}{sektor_etiket(sym_i)}</div></td>
              <td class="num" style="text-align:center !important;"><b class="mono" style="font-size:15px;color:{sk_clr};">{sk_v}</b><div><span class="badge {sk_cls}" style="font-size:9.5px;padding:1px 6px;">{sk_short}</span></div></td>
              <td>{dur_badge}{izle_alt_h}</td>
              <td><div style="display:flex;flex-wrap:wrap;gap:4px;">{a_pills}</div>{st_satir_h}</td>
              <td class="num price">{fiyat_15m_html(sym_i, float(it['TARAMA_FIYATI']), str(it['MUM']))}</td>
              <td class="num"><b class="mono" style="color:{rr_i10_clr};">{it['RR']:.1f}R</b><div class="sub">Stop {it['STOP_YUZDE']:.1f}%</div></td>
              <td class="num"><span class="acc-btn" id="btn-{sym_i}">▾ Detay</span></td>
            </tr>
            <tr class="acc-det" id="det-{sym_i}" style="display:none;">
              <td colspan="8" style="padding:10px 14px 14px 14px;background:#060609;border-bottom:1px solid rgba(255,255,255,0.09);white-space:normal;">
                {oz_card_html}
                <div class="sub" style="margin:2px 0 8px;color:#94a3b8;">📊 {html.escape(str(it.get('SKOR_KIRILIM','')), quote=True)} · <span style="color:#cbd5e1;">ATR %{it['ATR_PCT']:.1f} · ADX {it['ADX_DURUM']} · Hacim {it['HACIM_X']:.1f}x ({it['HACIM_M']:.1f}M ₺{akum_ek})</span> · <span style="color:#71717a;">RS 1A:{it.get('RS_1G',0):+.1f}% / 10G:{it.get('RS_4S',0):+.1f}%</span></div>
                <div class="i10-lad-slot" id="i10-lad-{sym_i}">{sr_strip_h}{_rr_bar_html(it['STOP_FIYAT'], it['FIYAT'], it['HEDEF_FIYAT'])}</div>
                <div class="sub" style="margin-top:6px;color:#d4d4d8;"><b>Stratejiler:</b> {html.escape(' · '.join(it.get('STRATEJILER', [])), quote=True)}</div>
                <div class="i10-actions">
                  <button type="button" class="rg-act-btn" onclick="event.stopPropagation();openRontgen('{sym_i}')">🔬 Tam Röntgen</button>
                  <button type="button" class="wl-star-btn" data-wl-sym="{sym_i}" onclick="event.stopPropagation();toggleWatch('{sym_i}')">☆ Takibe Al</button>
                </div>
              </td>
            </tr>"""
        ilk10_tablo = f"""
        <div class="twrap" id="ortak">
          <table class="tbl" id="i10tbl">
            <thead><tr>
              <th>#</th><th>HİSSE / GÜN %</th><th class="num" style="text-align:center !important;">SKOR</th><th>DURUM</th>
              <th>AİLE / TARAMA</th><th class="num">TARAMA / GÜNCEL</th><th class="num">R:R</th><th class="num">DETAY</th>
            </tr></thead>
            <tbody>{i10_rows}</tbody>
          </table>
        </div>"""
    else:
        ilk10_tablo = '<div class="empty" id="ortak">🧠 Şu an hard veto kapılarını ve ≥55 kalite barajını geçen aday bulunamadı.</div>'

    # BIST100 canlı günlük yüzde rozeti
    if xu100_fiyat is not None and xu100_gunluk is not None:
        xu_cls = "xu-pos" if xu100_gunluk > 0 else ("xu-neg" if xu100_gunluk < 0 else "xu-flat")
        xu_ok = "▲" if xu100_gunluk > 0 else ("▼" if xu100_gunluk < 0 else "•")
        bist100_rozet = f'<span class="xu-pill {xu_cls}">BIST100: {xu100_fiyat:,.0f} ({xu_ok} {xu100_gunluk:+.2f}%)</span>'.replace(",", ".")
    else:
        bist100_rozet = '<span class="xu-pill xu-flat">BIST100: —</span>'

    # 1) ANA PANEL (DİP + EMA)
    ana_n = len(ana_df)
    cifte_n = int((ana_df["_tip"] == "CIFTE_ONAY").sum()) if ana_n else 0
    dip_n = int((ana_df["DIP DURUM"] != "-").sum()) if ana_n else 0
    ema_n = int((ana_df["EMA DURUM"] != "-").sum()) if ana_n else 0
    yeni_n = int((ana_df["SINYAL YASI"] == "YENI").sum()) if ana_n else 0

    ana_rows = ""
    if ana_n > 0:
        for _, r in ana_df.iterrows():
            s = r["SEMBOL"]
            tip = r["_tip"]
            yeni = r["SINYAL YASI"] == "YENI"
            if tip == "CIFTE_ONAY":
                rcls = "row-gold"
                sbadge = f'<span class="badge b-gold">⭐ ÇİFTE ONAY</span><div class="sub">Dip:{r["DIP DURUM"]} · EMA:{r["EMA DURUM"]}</div>'
            elif tip == "DIP":
                rcls = ""
                sbadge = '<span class="badge b-dip">📉 DİP TARAMA</span>'
            else:
                rcls = ""
                sbadge = '<span class="badge b-ema">⚡ EMA SIKIŞMA</span>'

            yas_html = '<span class="dot-new">● YENİ</span>' if yeni else '<span class="dot-prev">◷ 1 BAR ÖNCE</span>'
            uzak = float(r["KIRILIM UZAK %"])
            u_clr = "#34d399" if uzak <= 1.5 else ("#fbbf24" if uzak <= 2.5 else "#f87171")
            hx = float(r["HACIM ORANI"])
            hx_html = f'<span class="vol-hi">🔥 {hx:.1f}x</span>' if hx >= 1.5 else f'<span class="sub">{hx:.1f}x ort.</span>'

            ana_rows += f"""
            <tr class="{rcls}" data-sym="{s}" data-dip="{1 if r['DIP DURUM']!='-' else 0}" data-ema="{1 if r['EMA DURUM']!='-' else 0}" data-combo="{1 if tip=='CIFTE_ONAY' else 0}" data-new="{1 if yeni else 0}">
              <td>{make_tv_link(s, '240')}{sym_price_pill(s, r['FIYAT'])}{yeni_rozet(s)}{f'<div class="sub">{sektor_etiket(s)}</div>' if sektor_map.get(s) else ''}</td>
              <td>{sbadge}<div style="margin-top:4px;">{yas_html}</div></td>
              <td class="num price">{fiyat_15m_html(s, r['FIYAT'], str(r['MUM ZAMANI']))}</td>
              <td class="num"><div style="color:{'#38bdf8' if r['DIP DURUM']!='-' else '#64748b'};font-weight:600;">{fmt_n(r['UST FIBO'], '.2f')}</div><div class="sub">Fark:{fmt_n(r['FIBO FARK %'], '.2f', '%')} · E34:{fmt_n(r['EMA34'], '.2f')}</div></td>
              <td class="num"><div style="color:{'#c4b5fd' if r['EMA DURUM']!='-' else '#64748b'};font-weight:600;">{fmt_n(r['EMA UST'], '.2f')} ({fmt_n(r['EMA SIKISMA %'], '.2f', '%')})</div><div class="sub">{fmt_n(r['EMA ALT'], '.2f')}–{fmt_n(r['EMA UST'], '.2f')} · {r['EMA DIZILIM']}</div></td>
              <td class="num" style="color:{u_clr};font-weight:700;">{fmt_n(uzak, '+.2f', '', '%')}</td>
              <td class="num"><div style="font-weight:600;">{fmt_n(r['RSI14'], '.1f')}</div><div class="sub">MA:{fmt_n(r['RSI EMA9'], '.1f')}</div></td>
              <td class="num"><div>{fmt_n(r['4H HACIM (M TL)'], '.2f', '', 'M')}</div><div>{hx_html}</div></td>
            </tr>"""
        ana_tablo = f"""
        <div class="filters" id="aflt">
          <button class="fbtn active" onclick="fAna('all',this)">Tümü ({ana_n})</button>
          <button class="fbtn" onclick="fAna('combo',this)">⭐ Çifte Onay ({cifte_n})</button>
          <button class="fbtn" onclick="fAna('dip',this)">📉 Dip Tarama ({dip_n})</button>
          <button class="fbtn" onclick="fAna('ema',this)">⚡ EMA Sıkışma ({ema_n})</button>
          <button class="fbtn" onclick="fAna('new',this)">● Sadece YENİ ({yeni_n})</button>
        </div>
        <div class="twrap"><table class="tbl" id="atbl">
          <thead><tr>
            <th>SEMBOL</th><th>STRATEJİ / YAŞ</th><th class="num">TARAMA / GÜNCEL</th>
            <th class="num">ÜST FİBO / EMA34</th><th class="num">EMA BANDI</th>
            <th class="num">KIRILIM %</th><th class="num">RSI 14</th><th class="num">4H HACİM</th>
          </tr></thead><tbody>{ana_rows}</tbody></table></div>"""
    else:
        ana_tablo = '<div class="empty">🔍 Mevcut 4H mumda DİP TARAMA veya EMA SIKIŞMA kriterine uyan hisse bulunamadı.</div>'

    # 2) DÜŞEN KIRILIMI PANELİ
    dk_toplam_hits = sum(len(v) for v in dk_results.values())
    multi_hits = [(k, v) for k, v in sorted(dk_multi.items()) if len(v) >= 2]
    multi_html = ""
    if multi_hits:
        chips = "".join([
            f'<div class="multi-chip" data-sym="{sym}">{make_tv_link(sym, "240")}{sym_price_pill(sym)} <span class="multi-tfs">{" · ".join(tfs)}</span></div>'
            for sym, tfs in multi_hits
        ])
        multi_html = f'<div class="multi-box"><div class="multi-title">🔥 ÇOKLU PERİYOT KIRILIMI ({len(multi_hits)} Hisse)</div><div class="multi-grid">{chips}</div></div>'

    def dk_card(title, color, items, tv_tf):
        items_sorted = sorted(items, key=lambda x: x["Uzaklık"])
        if not items_sorted:
            rhtml = '<tr><td colspan="3" class="empty-row">Kırılım bulunamadı</td></tr>'
        else:
            rhtml = "".join([
                f'<tr data-sym="{it["Hisse"]}"><td>{make_tv_link(it["Hisse"], tv_tf)}{sym_price_pill(it["Hisse"], it["Fiyat"])}{" 🔥" if len(dk_multi[it["Hisse"]])>=2 else ""}{yeni_rozet(it["Hisse"])}</td>'
                f'<td class="num">{fiyat_15m_html(it["Hisse"], it["Fiyat"], it.get("İlk Tespit", tr_time))}</td>'
                f'<td class="num {"dist-pos" if it["Uzaklık"]>=0 else "dist-neg"}">{it["Uzaklık"]:+.2f}%</td></tr>'
                for it in items_sorted
            ])
        return f"""
        <div class="dk-card">
          <div class="dk-chdr" style="border-top:3px solid {color};">
            <span>{title}</span>
            <span class="dk-badge" style="background:{color}22;color:{color};">{len(items_sorted)} Hisse</span>
          </div>
          <div class="dk-twrap">
            <table class="tbl dk-tbl"><thead><tr><th>HİSSE</th><th class="num">TARAMA / GÜNCEL</th><th class="num">UZAKLIK</th></tr></thead><tbody>{rhtml}</tbody></table>
          </div>
        </div>"""

    # 3) TD SEQUENTIAL PANELİ (GÜNLÜK & HAFTALIK)
    td_gunluk_n = sum(1 for r in td_sonuclar if r["Periyot"] == "Günlük")
    td_haftalik_n = sum(1 for r in td_sonuclar if r["Periyot"] == "Haftalık")
    td_rows = ""
    if td_sonuclar:
        td_df = pd.DataFrame(td_sonuclar).sort_values(by=["Periyot", "Sinyal", "Hisse"], ascending=[False, True, True]).reset_index(drop=True)
        for idx, row in td_df.iterrows():
            tf_code = "D"
            haftalik_mi = row["Periyot"] == "Haftalık"
            p_cls = "b-ema" if haftalik_mi else "b-dip"
            p_lbl = ("Haftalık · Geçici" if hafta_ici_gecici else "Haftalık") if haftalik_mi else "Günlük"
            s_cls = "b-gold" if "9-13-9" in row["Sinyal"] else "b-pb"
            k_stop = f"{row['Kurulum Stop Alt']:.2f} ₺" if pd.notna(row["Kurulum Stop Alt"]) else "—"
            s_stop = f"{row['Sayım Stop Alt']:.2f} ₺" if pd.notna(row["Sayım Stop Alt"]) else "—"
            ilk_td = row.get("İlk Tespit", tr_time)
            td_rows += f"""
            <tr data-sym="{row['Hisse']}">
              <td class="sub">{idx+1}</td>
              <td>{make_tv_link(row['Hisse'], tf_code)}{sym_price_pill(row['Hisse'], row['Son Fiyat'])}{yeni_rozet(row['Hisse'])}</td>
              <td><span class="badge {p_cls}">{p_lbl}</span></td>
              <td><span class="badge {s_cls}">{row['Sinyal']}</span></td>
              <td class="num price">{fiyat_15m_html(row['Hisse'], row['Son Fiyat'], ilk_td)}</td>
              <td class="num sub">{k_stop}</td>
              <td class="num sub">{s_stop}</td>
              <td class="sub">{ilk_td}</td>
            </tr>"""
    else:
        td_rows = '<tr><td colspan="8" class="empty-row">9-13-9 İdeal Alış veya T-AL sinyali üreten hisse bulunamadı.</td></tr>'

    # 4) KARMA TARAMA PANELİ (4S + GÜNLÜK VCP, ÜÇLÜ UYANIŞ & DİPBOOM)
    ek_n = len(ek_df)
    pb_n = int(ek_df["_pb"].sum()) if ek_n else 0
    sqz_n = int(ek_df["_sqz"].sum()) if ek_n else 0
    rs_n = int(ek_df["_rs"].sum()) if ek_n else 0
    div_n = int(ek_df["_div"].sum()) if ek_n else 0
    vcp_n = int(ek_df["_vcp"].sum()) if ek_n else 0
    uclu_n = int(ek_df["_uclu"].sum()) if ek_n else 0
    dipboom_n = int(ek_df["_dipboom"].sum()) if (ek_n and "_dipboom" in ek_df.columns) else 0
    coklu_n = int((ek_df["_adet"] >= 2).sum()) if ek_n else 0

    # 5) MALİBABA PRO PANELİ (1G EMA34 -0.5% .. +3.5% Taze Kalkış + Kalite Skoru)
    mb_n = len(malibaba_df)
    mb_aplus_n = int((malibaba_df["SKOR"] >= 75).sum()) if (mb_n and "SKOR" in malibaba_df.columns) else 0
    mb_onay_n = int(malibaba_df["_diger_onay"].sum()) if (mb_n and "_diger_onay" in malibaba_df.columns) else 0
    mb_yeni_kir_n = int((malibaba_df["_durum_kod"] == "YENI").sum()) if mb_n else 0
    mb_taze_n = int((malibaba_df["_durum_kod"] == "TAZE").sum()) if mb_n else 0
    mb_cizgi_n = int((malibaba_df["_durum_kod"] == "CIZGIDE").sum()) if mb_n else 0
    mb_macd_n = int(malibaba_df["_macd_al"].sum()) if (mb_n and "_macd_al" in malibaba_df.columns) else 0
    mb_rs_n = int(malibaba_df["_rs_pos"].sum()) if (mb_n and "_rs_pos" in malibaba_df.columns) else 0
    mb_e200_n = int(malibaba_df["_ema200_ustu"].sum()) if mb_n else 0
    mb_rows = ""
    if mb_n > 0:
        for idx, row in malibaba_df.iterrows():
            s_mb = str(row["SEMBOL"])
            dkod = str(row["_durum_kod"])
            det = str(row["DURUM"])
            if dkod == "YENI":
                d_badge = f'<span class="badge b-lime">🟢 {det}</span>'
            elif dkod == "TAZE":
                d_badge = f'<span class="badge b-pb">▲ {det}</span>'
            else:
                d_badge = f'<span class="badge b-gold">◆ {det}</span>'
            skor_v = int(row.get("SKOR", 0))
            derece_v = str(row.get("DERECE", "B"))
            skor_tip = html.escape(str(row.get("SKOR_DETAY", "")), quote=True)
            if skor_v >= 75:
                sk_clr, sk_bcls = "#a3e635", "b-lime"
            elif skor_v >= 55:
                sk_clr, sk_bcls = "#38bdf8", "b-dip"
            else:
                sk_clr, sk_bcls = "#a1a1aa", "b-ema"
            sk_html = f'<b class="mono" style="font-size:14.5px;color:{sk_clr};" title="{skor_tip}">{skor_v}</b><div><span class="badge {sk_bcls}" style="font-size:9.5px;padding:1px 6px;" title="{skor_tip}">{derece_v}</span></div>'

            e34_fark = float(row["EMA34 FARK %"])
            e34_ok = str(row.get("EMA34 OK", ""))
            e34_egim = float(row.get("EMA34 EGIM %", 0.0))
            fark_cls = "dist-pos" if e34_fark >= 0 else "dist-flat"
            ok_clr = "#34d399" if e34_ok == "↗" else ("#fb7185" if e34_ok == "↘" else "#a1a1aa")

            macd_al = bool(row.get("_macd_al", False))
            macd_hup = bool(row.get("_macd_hist_up", False))
            macd_badge = '<span class="badge b-pb" style="font-size:10px;padding:1px 7px;">MACD AL</span>' if macd_al else (f'<span class="badge b-gold" style="font-size:10px;padding:1px 7px;">SAT↑</span>' if macd_hup else '<span class="badge b-sqz" style="font-size:10px;padding:1px 7px;">SAT</span>')
            rs_v = float(row.get("RS 20G", 0.0))
            rs_cls = "dist-pos" if rs_v > 0 else ("dist-neg" if rs_v < 0 else "dist-flat")

            cg_v = float(row["MUM GUCU"])
            cg_cls = "dist-pos" if cg_v >= 0.85 else ""
            rvol_v = float(row["RVOL 1G"])
            rvol_h = f'<span class="vol-hi">{rvol_v:.2f}x</span>' if rvol_v >= 1.2 else f"{rvol_v:.2f}x"
            ciro_20m = float(row.get("CIRO 20G (M TL)", row["CIRO 1G (M TL)"]))

            rr_v = float(row.get("RR 60G", 0.0))
            risk_v = float(row.get("RISK %", 0.0))
            hd_v = float(row.get("HEDEF 60G %", 0.0))
            stop_v = float(row.get("STOP 5G", 0.0))
            rr_clr = "#34d399" if rr_v >= 3.0 else ("#a3e635" if rr_v >= 2.0 else ("#fbbf24" if rr_v >= 1.5 else "#fb7185"))
            e50_warn = bool(row.get("_e50_duvar_yakin", False))
            e50_flag_txt = f' <span style="color:#fbbf24;" title="EMA50 hemen üstte">⚠️</span>' if e50_warn else ""
            tr_txt = str(row.get("TREND", ""))
            tr_clr = "#34d399" if "EMA200✓" in tr_txt else ("#fbbf24" if e50_warn else "#a1a1aa")

            diger_txt = str(row.get("DIGER ONAY", "")).strip()
            diger_h = f'<div style="margin-top:3px;"><span class="ana-tag" style="margin-left:0;font-size:9.5px;">⭐ {html.escape(diger_txt, quote=True)}</span></div>' if diger_txt else ""

            e200_flag = "1" if bool(row["_ema200_ustu"]) else "0"
            mb_yeni_flag = "1" if bool(row.get("_yeni_mb", False)) else "0"
            mb_yeni_rozet = ' <span class="badge-new">🆕 YENİ</span>' if mb_yeni_flag == "1" else ""
            mb_rows += f"""
            <tr class="{'row-gold' if skor_v>=75 else ''}" data-sym="{s_mb}" data-aplus="{1 if skor_v>=75 else 0}" data-onay="{1 if diger_txt else 0}" data-yeni="{1 if dkod=='YENI' else 0}" data-taze="{1 if dkod=='TAZE' else 0}" data-cizgi="{1 if dkod=='CIZGIDE' else 0}" data-macd="{1 if macd_al else 0}" data-rs="{1 if rs_v>0 else 0}" data-e200="{e200_flag}" data-new="{mb_yeni_flag}">
              <td class="sub">{idx+1}</td>
              <td>{make_tv_link(s_mb, 'D')}{sym_price_pill(s_mb, float(row['FIYAT']))}{mb_yeni_rozet} {sektor_etiket(s_mb)}{diger_h}</td>
              <td class="num" style="text-align:center !important;">{sk_html}</td>
              <td>{d_badge}</td>
              <td class="num price">{fiyat_15m_html(s_mb, float(row['FIYAT']), str(row['MUM ZAMANI']))}</td>
              <td class="num mono">{float(row['EMA34']):.2f} ₺ <span style="color:{ok_clr};" title="EMA34 5G eğim: {e34_egim:+.2f}%">{e34_ok}</span><div class="sub {fark_cls}">{e34_fark:+.2f}%</div></td>
              <td class="num">{macd_badge}<div class="sub {rs_cls}">RS {rs_v:+.1f}%</div></td>
              <td class="num">{fmt_n(row['RSI14'], '.1f')}<div class="sub {cg_cls}">Mum {cg_v:.2f}</div></td>
              <td class="num">{rvol_h}<div class="sub">{ciro_20m:.0f}M ₺</div></td>
              <td class="num"><b class="mono" style="color:{rr_clr};">{rr_v:.1f}R</b>{e50_flag_txt}<div class="sub" title="5G dip stop: {stop_v:.2f} ₺">-{risk_v:.1f}% · +{hd_v:.1f}%</div><div class="sub" style="color:{tr_clr};font-size:10px;">{html.escape(tr_txt, quote=True)}</div></td>
            </tr>"""
        mb_tablo = f"""
        <div class="filters" id="mflt">
          <button class="fbtn active" onclick="fMalibaba('all',this)">Tümü ({mb_n})</button>
          <button class="fbtn" onclick="fMalibaba('aplus',this)">🔥 A+ ≥75 ({mb_aplus_n})</button>
          <button class="fbtn" onclick="fMalibaba('onay',this)">⭐ Diğer Onaylı ({mb_onay_n})</button>
          <button class="fbtn" onclick="fMalibaba('yeni',this)">🟢 Yeni Kırdı ({mb_yeni_kir_n})</button>
          <button class="fbtn" onclick="fMalibaba('taze',this)">▲ 2–3. Gün ({mb_taze_n})</button>
          <button class="fbtn" onclick="fMalibaba('cizgi',this)">◆ Çizgide ({mb_cizgi_n})</button>
          <button class="fbtn" onclick="fMalibaba('macd',this)">MACD AL ({mb_macd_n})</button>
          <button class="fbtn" onclick="fMalibaba('rs',this)">RS+ ({mb_rs_n})</button>
          <button class="fbtn" onclick="fMalibaba('e200',this)">EMA200 Üstü ({mb_e200_n})</button>
        </div>
        <div class="twrap">
          <table class="tbl" id="mtbl">
            <thead><tr>
              <th>#</th><th>HİSSE / ONAY</th><th class="num" style="text-align:center !important;">SKOR</th><th>DURUM</th>
              <th class="num">TARAMA / GÜNCEL</th><th class="num">1G EMA34</th>
              <th class="num">MACD / RS</th><th class="num">RSI / MUM</th>
              <th class="num">RVOL / 20G</th><th class="num">R:R / TREND</th>
            </tr></thead>
            <tbody>{mb_rows}</tbody>
          </table>
        </div>"""
    else:
        mb_tablo = '<div class="empty">Bu taramada MALİBABA kriterlerine (1G EMA34 -%0.5..+%3.5 · EMA20 üstü · RSI 50–62↑ · Mum gücü ≥0.65 · Günlük ≤+%5) uyan hisse bulunamadı.</div>'

    ek_rows = ""
    if ek_n > 0:
        for _, r in ek_df.iterrows():
            roz = []
            if r["_pb"]:
                roz.append('<span class="badge b-pb">📈 PULLBACK</span>')
            if r["_sqz"]:
                roz.append('<span class="badge b-sqz">💣 SQUEEZE</span>')
            if r["_rs"]:
                roz.append('<span class="badge b-rs">🚀 LİDER RS</span>')
            if r["_div"]:
                roz.append('<span class="badge b-div">🧲 AKILLI DİP</span>')
            if r["_vcp"]:
                roz.append('<span class="badge b-dip">💎 VCP (1G)</span>')
            if r["_uclu"]:
                roz.append('<span class="badge b-gold">⚡ 1G ÜÇLÜ UYANIŞ</span>')
            dipboom_flag = bool(r.get("_dipboom", False))
            if dipboom_flag:
                roz.append('<span class="badge b-sqz" style="background:rgba(244,63,94,0.16);color:#fda4af;border-color:rgba(244,63,94,0.35);">💥 DİPBOOM (1G)</span>')
            ana_tag = '<span class="ana-tag">★ ANA</span>' if r["_ana_var"] else ""
            rs_v = float(r["XU100 FARK (20B %)"])
            rs_clr = "#34d399" if rs_v >= 0 else "#f87171"
            hx = float(r["HACIM ORANI"])
            hx_html = f'<span class="vol-hi">🔥 {hx:.1f}x</span>' if hx >= 1.5 else f'<span class="sub">{hx:.1f}x ort.</span>'

            ek_rows += f"""
            <tr class="{'row-gold' if r['_adet']>=2 else ''}" data-sym="{r['SEMBOL']}"
                data-pb="{1 if r['_pb'] else 0}" data-sqz="{1 if r['_sqz'] else 0}"
                data-rs="{1 if r['_rs'] else 0}" data-div="{1 if r['_div'] else 0}"
                data-vcp="{1 if r['_vcp'] else 0}" data-uclu="{1 if r['_uclu'] else 0}"
                data-dipboom="{1 if dipboom_flag else 0}"
                data-multi="{1 if r['_adet']>=2 else 0}">
              <td>{make_tv_link(r['SEMBOL'], '240')}{sym_price_pill(r['SEMBOL'], r['FIYAT'])} {ana_tag}{yeni_rozet(r['SEMBOL'])}{f'<div class="sub">{sektor_etiket(r["SEMBOL"])}</div>' if sektor_map.get(r['SEMBOL']) else ''}</td>
              <td><div style="display:flex;flex-wrap:wrap;gap:4px;">{' '.join(roz)}</div></td>
              <td class="num price">{fiyat_15m_html(r['SEMBOL'], r['FIYAT'], str(r['MUM ZAMANI']))}</td>
              <td class="num" style="font-weight:600;">{html.escape(str(r['KRITIK SEVIYE']), quote=True)}</td>
              <td class="num">{fmt_n(r['RSI14'], '.1f')}</td>
              <td class="num" style="color:{rs_clr};font-weight:700;">{fmt_n(rs_v, '+.1f', '', '%')}</td>
              <td class="num"><div>{fmt_n(r['4H HACIM (M TL)'], '.2f', '', 'M')}</div><div>{hx_html}</div></td>
              <td class="sub" style="color:#94a3b8;">{html.escape(str(r['DETAY']), quote=True)}</td>
            </tr>"""
        ek_tablo = f"""
        <div class="filters" id="eflt">
          <button class="fbtn active" onclick="fEk('all',this)">Tümü ({ek_n})</button>
          <button class="fbtn" onclick="fEk('dipboom',this)">💥 DİPBOOM ({dipboom_n})</button>
          <button class="fbtn" onclick="fEk('vcp',this)">💎 VCP 1G ({vcp_n})</button>
          <button class="fbtn" onclick="fEk('uclu',this)">⚡ 1G Üçlü Uyanış ({uclu_n})</button>
          <button class="fbtn" onclick="fEk('pb',this)">📈 Pullback ({pb_n})</button>
          <button class="fbtn" onclick="fEk('sqz',this)">💣 Squeeze ({sqz_n})</button>
          <button class="fbtn" onclick="fEk('rs',this)">🚀 Lider RS ({rs_n})</button>
          <button class="fbtn" onclick="fEk('div',this)">🧲 Akıllı Dip ({div_n})</button>
          <button class="fbtn" onclick="fEk('multi',this)">🔥 Çoklu 2+ ({coklu_n})</button>
        </div>
        <div class="twrap"><table class="tbl" id="etbl">
          <thead><tr>
            <th>SEMBOL</th><th>STRATEJİ</th><th class="num">TARAMA / GÜNCEL</th><th class="num">KRİTİK SEVİYE</th>
            <th class="num">RSI 14</th><th class="num">XU100 (20B)</th><th class="num">4H HACİM</th><th>DETAY</th>
          </tr></thead><tbody>{ek_rows}</tbody></table></div>"""
    else:
        ek_tablo = '<div class="empty">🧪 Mevcut taramada Karma Tarama kriterine uyan hisse bulunamadı.</div>'

    # Tek Sepet Riski (ILK10 sektor yogunlugu uyarisi)
    def _tr_yuzde_ek(n: int) -> str:
        n = int(abs(n))
        if n == 100:
            return "ü"
        on_ek = {0: "ı", 10: "u", 20: "si", 30: "u", 40: "ı", 50: "si", 60: "ı", 70: "i", 80: "i", 90: "ı"}
        bir_ek = {1: "i", 2: "si", 3: "ü", 4: "ü", 5: "i", 6: "sı", 7: "si", 8: "i", 9: "u"}
        if n % 10 == 0:
            return on_ek.get(n % 100, "i")
        return bir_ek.get(n % 10, "i")

    sepet_uyari_html = ""
    if ilk10_n >= 2:
        i10_sek_say = Counter(sektor_map.get(x["SEMBOL"], "") for x in ilk10_list if sektor_map.get(x["SEMBOL"], ""))
        if i10_sek_say:
            top_sek, top_cnt = i10_sek_say.most_common(1)[0]
            sek_oran = round(top_cnt / ilk10_n * 100.0)
            if (ilk10_n >= 3 and sek_oran >= 50) or (ilk10_n == 2 and top_cnt == 2):
                sepet_uyari_html = (
                    f'<div class="sepet-warn">🧩 <b>Tek Sepet Uyarısı:</b> İLK10 adaylarının <b>%{sek_oran}</b>&rsquo;{_tr_yuzde_ek(sek_oran)} '
                    f'({top_cnt}/{ilk10_n}) <b>{html.escape(top_sek, quote=True)}</b> sektöründe — riski tek sektöre yığmayın.</div>'
                )

    # 2'li Emir Pususu (Pullback Pususu & R1 Kirilim Esiginde — acilir/kapanir)
    pusu_html = ""
    if pusu_pullback or pusu_r1:
        def _pusu_kart_uret(liste, mod: str) -> str:
            if not liste:
                return '<div class="sub" style="padding:8px 2px;">Bu kategoride şu an likit (≥15M ₺) pusu adayı bulunmuyor.</div>'
            out_c = ""
            for p_it in liste:
                s_p = p_it["SEMBOL"]
                sk_p = int(p_it.get("SKOR", 0))
                sk_c = "#a3e635" if sk_p >= 75 else ("#22d3ee" if sk_p >= 65 else "#fbbf24")
                gp_p = p_it.get("GUNLUK_PCT")
                gp_h = f'<span class="{"dist-pos" if gp_p > 0 else ("dist-neg" if gp_p < 0 else "dist-flat")}" style="font-size:10.5px;">{gp_p:+.1f}%</span>' if isinstance(gp_p, (int, float)) and np.isfinite(gp_p) else ""
                sek_h = sektor_etiket(s_p)
                pk_chk = f"{'PUSU_PB' if mod == 'pb' else 'PUSU_R1'}:{s_p}"
                tetik_rozet = ' <span class="badge b-pb" style="font-size:9px;padding:1px 6px;">✅ Bugün Tetiklendi</span>' if pk_chk in pusu_tetik_set else ""
                if mod == "pb":
                    trg_satir = f'<span>⏳ Pullback Bandı: <b>{float(p_it["ALIM_ALT"]):.2f}–{float(p_it["ALIM_UST"]):.2f} ₺</b></span>'
                    alt_satir = f'<span>🛡️ {float(p_it["STOP_FIYAT"]):.2f} → {float(p_it["HEDEF_FIYAT"]):.2f} ({float(p_it["RR"]):.1f}R)</span>'
                else:
                    r1_lv = (p_it.get("SR") or {}).get("r1") or {}
                    r2_lv = (p_it.get("SR") or {}).get("r2") or {}
                    r1_s = f"{float(r1_lv['fiyat']):.2f} ₺ ({float(r1_lv.get('pct', 0)):+.1f}%)" if r1_lv.get("fiyat") else "—"
                    r2_s = f"{float(r2_lv['fiyat']):.2f} ₺" if r2_lv.get("fiyat") else "—"
                    trg_satir = f'<span>🧱 Kırılım Tetik (R1): <b style="color:#fcd34d;">{r1_s}</b></span>'
                    alt_satir = f'<span>🎯 R1 üstü R2: <b>{r2_s}</b> ({float(p_it.get("RR_R2", 0)):.1f}R) · Stop {float(p_it["STOP_FIYAT"]):.2f}</span>'
                out_c += f"""
                <div class="dl-card" onclick="openRontgen('{s_p}')">
                  <div class="dl-top">
                    <div style="display:flex;align-items:center;gap:5px;min-width:0;flex-wrap:wrap;">
                      {make_tv_link(s_p, 'D', 'dl-sym', show_rg=False)}
                      <button type="button" class="wl-star-btn wl-mini" data-wl-sym="{s_p}" title="{s_p} Takibe Al" onclick="event.stopPropagation();toggleWatch('{s_p}')">☆</button>{tetik_rozet}
                    </div>
                    <span class="mono" style="font-size:12px;font-weight:800;color:{sk_c};">{sk_p}/100</span>
                  </div>
                  <div class="dl-meta">
                    <b class="mono" style="color:#fff;">{float(p_it['FIYAT']):.2f} ₺</b> {gp_h}
                    <span class="mono" style="color:#94a3b8;">E34 {float(p_it.get('E34_UZAK_PCT', 0)):+.1f}%</span>
                    <span class="mono" style="color:#67e8f9;">RS {float(p_it.get('RS_FARK', 0)):+.1f}%</span>
                  </div>
                  <div class="dl-levels">{trg_satir}{alt_satir}</div>
                  {f'<div style="margin-top:4px;">{sek_h}</div>' if sek_h else ''}
                </div>"""
            return f'<div class="dl-grid">{out_c}</div>'

        pb_aktif = bool(pusu_pullback)
        pusu_html = f"""
        <details class="dl-wrap pusu-wrap pusu-details">
          <summary class="pusu-sum">
            <span>🎯 Emir Pususu — Tetik Bekleyenler ({len(pusu_pullback) + len(pusu_r1)})</span>
            <span class="dl-sub">⏳ Pullback: <b>{len(pusu_pullback)}</b> · 🧱 R1 Eşiğinde: <b>{len(pusu_r1)}</b> · Görmek için tıkla</span>
          </summary>
          <div class="pusu-body">
            <div class="pusu-tabs" style="margin-bottom:8px;">
              <button type="button" class="fbtn{' active' if pb_aktif else ''}" onclick="switchPusu('pb',this)">⏳ Pullback ({len(pusu_pullback)})</button>
              <button type="button" class="fbtn{'' if pb_aktif else ' active'}" onclick="switchPusu('r1',this)">🧱 R1 Kırılım Eşiğinde ({len(pusu_r1)})</button>
            </div>
            <div id="pusu-pane-pb" style="display:{'block' if pb_aktif else 'none'};">{_pusu_kart_uret(pusu_pullback, 'pb')}</div>
            <div id="pusu-pane-r1" style="display:{'none' if pb_aktif else 'block'};">{_pusu_kart_uret(pusu_r1, 'r1')}</div>
          </div>
        </details>"""

    # Veto Cekmecesi (FATHERPRO İLK10 disindaki en yuksek puanli vetolular)
    gosterilen_ilk10_set = set(ilk10_sym_set)
    veto_kalan = [va for va in veto_adaylar if va["SEMBOL"] not in gosterilen_ilk10_set]
    veto_drawer_html = ""
    if veto_kalan:
        v_kat_say = {"pullback": 0, "direnc": 0, "endeks": 0, "likidite": 0, "trendskor": 0}
        v_rows = ""
        for vi, va in enumerate(veto_kalan, start=1):
            v_gp = va.get("GUNLUK_PCT")
            if isinstance(v_gp, (int, float)) and np.isfinite(v_gp):
                v_gp_cls = "dist-pos" if v_gp > 0 else ("dist-neg" if v_gp < 0 else "dist-flat")
                v_gp_h = f' <span class="{v_gp_cls}">({v_gp:+.1f}%)</span>'
            else:
                v_gp_h = ""
            v_sk = f"{va['SKOR']}/100" if va["SKOR"] > 0 else "—"
            raw_kat = str(va.get("KAT", "skor"))
            v_kat_disp = "trendskor" if raw_kat in ("trend", "skor") else raw_kat
            if v_kat_disp not in v_kat_say:
                v_kat_disp = "trendskor"
            v_kat_say[v_kat_disp] += 1
            v_rows += f"""
            <tr data-sym="{va['SEMBOL']}" data-kat="{v_kat_disp}">
              <td class="sub">{vi}</td>
              <td>{make_tv_link(va['SEMBOL'])}{sym_price_pill(va['SEMBOL'], va['FIYAT'], va.get('GUNLUK_PCT'))} {sektor_etiket(va['SEMBOL'])}</td>
              <td class="num"><b>{v_sk}</b></td>
              <td class="num">{va['FIYAT']:.2f} ₺{v_gp_h}</td>
              <td class="num {'dist-pos' if va['RS_FARK']>=0 else 'dist-neg'}">{va['RS_FARK']:+.1f}%</td>
              <td style="color:#fbbf24;font-size:12px;">{html.escape(str(va['SEBEP']), quote=True)}</td>
              <td class="sub">{html.escape(str(va['GRUP_STR']), quote=True)}</td>
            </tr>"""
        v_chip_defs = [
            ("pullback", "⏳ Pullback/Şişmiş"),
            ("direnc", "⚖️ R:R/Direnç"),
            ("endeks", "🛡️ Endeks"),
            ("likidite", "💧 Sığ"),
            ("trendskor", "📉 Trend/Skor"),
        ]
        v_chips_html = f'<button type="button" class="fbtn active" onclick="fVeto(\'all\',this)">Tümü ({len(veto_kalan)})</button>'
        for k_id, k_lbl in v_chip_defs:
            if v_kat_say[k_id] > 0:
                v_chips_html += f'<button type="button" class="fbtn" onclick="fVeto(\'{k_id}\',this)">{k_lbl} ({v_kat_say[k_id]})</button>'
        veto_drawer_html = f"""
        <details class="veto-drawer">
          <summary>🛡️ Diğer Veto Çekmecesi — Skor sırasıyla en yakın {len(veto_kalan)} aday (görmek için tıkla)</summary>
          <div class="filters" id="vflt" style="margin-top:10px;margin-bottom:8px;">{v_chips_html}</div>
          <div class="twrap"><table class="tbl" id="vtbl">
            <thead><tr>
              <th>#</th><th>HİSSE</th><th class="num">SKOR</th><th class="num">GÜNCEL FİYAT</th>
              <th class="num">XU100 RS</th><th>VETO SEBEBİ</th><th>AİLELER</th>
            </tr></thead><tbody>{v_rows}</tbody></table></div>
        </details>"""

    if seans_durum == "ACIK":
        seans_rozet = '<span class="live-pill live-on">● SEANS AÇIK</span>'
    elif seans_durum == "KAPANIS":
        seans_rozet = '<span class="live-pill live-close">🔔 KAPANIŞ TARAMASI</span>'
    else:
        seans_rozet = '<span class="live-pill live-off">🌙 SEANS KAPALI</span>'

    if kaynak_kod == "BIGPARA":
        uyari = '<div class="warn">⚠ TradingView bağlantısı alınamadığı için Bigpara yedek listesi tarandı (sektör ve TV kapanış verisi sınırlı olabilir).</div>'
    elif kaynak_kod == "SABIT_55":
        uyari = '<div class="warn">⚠ TradingView ve Bigpara bağlantısı alınamadığı için 55 hisseli sabit yedek liste tarandı.</div>'
    elif kaynak_kod == "TV_EKSIK":
        uyari = f'<div class="warn">⚠ TradingView beklenenden az hisse ({toplam_hisse}) döndürdü; tarama kısmi evrenle yapıldı.</div>'
    else:
        uyari = ""

    return f"""<!DOCTYPE html>
<html lang="tr">
<head>
  <meta charset="UTF-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0" />
  <title>FATHERPRO TARAMA MERKEZİ</title>
  <link rel="icon" type="image/svg+xml" href="data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 64 64'%3E%3Crect width='64' height='64' rx='16' fill='%23070b14'/%3E%3Crect x='2.5' y='2.5' width='59' height='59' rx='13.5' fill='none' stroke='%2322d3ee' stroke-width='3' stroke-opacity='0.78'/%3E%3Cpolyline points='12,44 25,31 35,38 51,19' fill='none' stroke='%2310b981' stroke-width='5.5' stroke-linecap='round' stroke-linejoin='round'/%3E%3Ccircle cx='51' cy='19' r='4.5' fill='%2322d3ee'/%3E%3C/svg%3E" />
  <link rel="preconnect" href="https://fonts.googleapis.com" />
  <link rel="preconnect" href="https://fonts.gstatic.com" crossorigin />
  <link href="https://fonts.googleapis.com/css2?family=Plus+Jakarta+Sans:wght@400;500;600;700;800&family=JetBrains+Mono:wght@500;600;700&display=swap" rel="stylesheet" />
  <style>
    :root {{
      --bg: #05070c;
      --surface: rgba(12, 15, 22, 0.92);
      --surface-solid: #0c0f16;
      --surface-2: #121722;
      --surface-3: #181f2e;
      --border: rgba(255, 255, 255, 0.075);
      --border-hi: rgba(255, 255, 255, 0.16);
      --text: #f8fafc;
      --text-2: #94a3b8;
      --muted: #64748b;
      --green: #10b981;
      --red: #f43f5e;
      --gold: #f59e0b;
      --cyan: #22d3ee;
    }}
    * {{ box-sizing: border-box; }}
    html {{ scroll-behavior: smooth; }}
    body {{
      margin: 0; padding: 0;
      background:
        radial-gradient(900px 420px at 14% -8%, rgba(34, 211, 238, 0.085), transparent 62%),
        radial-gradient(850px 420px at 88% -6%, rgba(99, 102, 241, 0.08), transparent 60%),
        var(--bg);
      background-attachment: fixed;
      color: var(--text);
      font-family: "Plus Jakarta Sans", -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif;
      line-height: 1.48;
      -webkit-font-smoothing: antialiased;
    }}
    ::-webkit-scrollbar {{ width: 7px; height: 7px; }}
    ::-webkit-scrollbar-track {{ background: #06080f; }}
    ::-webkit-scrollbar-thumb {{ background: #1e2638; border-radius: 99px; }}
    ::-webkit-scrollbar-thumb:hover {{ background: #334155; }}
    .mono {{ font-family: "JetBrains Mono", ui-monospace, SFMono-Regular, monospace; font-variant-numeric: tabular-nums; }}
    .topbar {{
      position: sticky; top: 0; z-index: 50;
      background: rgba(6, 9, 15, 0.80);
      backdrop-filter: blur(22px) saturate(140%);
      -webkit-backdrop-filter: blur(22px) saturate(140%);
      border-bottom: 1px solid rgba(255, 255, 255, 0.07);
      padding: 10px 18px;
    }}
    .topbar-in {{
      max-width: 1360px; margin: 0 auto;
      display: flex; justify-content: space-between; align-items: center;
      flex-wrap: wrap; gap: 10px;
    }}
    .brand {{ font-size: 15px; font-weight: 800; letter-spacing: -0.02em; color: #ffffff; display: flex; align-items: center; gap: 9px; flex-wrap: wrap; }}
    .brand-txt {{
      background: linear-gradient(90deg, #ffffff 0%, #bae6fd 55%, #22d3ee 100%);
      -webkit-background-clip: text; -webkit-text-fill-color: transparent;
      letter-spacing: -0.025em;
    }}
    .nav {{ display: flex; flex-wrap: wrap; gap: 5px; }}
    .nav a {{
      color: #cbd5e1; text-decoration: none; font-size: 11.5px; font-weight: 600;
      background: rgba(18, 23, 34, 0.85); border: 1px solid var(--border); padding: 5px 11px; border-radius: 999px;
      transition: transform .14s ease, background .14s ease, border-color .14s ease, color .14s ease;
    }}
    .nav a.nav-ai {{ border-color: rgba(34,211,238,.45); color: #67e8f9; background: rgba(34,211,238,.09); box-shadow: 0 0 18px rgba(34,211,238,.10); }}
    .nav a.nav-gold {{ border-color: rgba(245,158,11,.42); color: #fbbf24; background: rgba(245,158,11,.08); }}
    .nav a.nav-orange {{ border-color: rgba(249,115,22,.38); color: #fdba74; background: rgba(249,115,22,.07); }}
    .nav a.nav-blue {{ border-color: rgba(56,189,248,.38); color: #7dd3fc; background: rgba(56,189,248,.07); }}
    .nav a.nav-green {{ border-color: rgba(16,185,129,.38); color: #6ee7b7; background: rgba(16,185,129,.07); }}
    .nav a.nav-purple {{ border-color: rgba(168,85,247,.38); color: #d8b4fe; background: rgba(168,85,247,.07); }}
    .nav a.nav-lime {{ border-color: rgba(132,204,22,.40); color: #bef264; background: rgba(132,204,22,.08); }}
    .nav a.nav-excel {{ border-color: rgba(16,185,129,.42); color: #34d399; background: rgba(16,185,129,.10); }}
    .nav a:hover {{ transform: translateY(-1px); background: #f8fafc; color: #05070c; border-color: #f8fafc; }}
    .nav a.nav-ai:hover {{ background: #22d3ee; color: #05070c; border-color: #22d3ee; }}
    .nav a.nav-gold:hover {{ background: #f59e0b; color: #05070c; border-color: #f59e0b; }}
    .nav a.nav-orange:hover {{ background: #f97316; color: #05070c; border-color: #f97316; }}
    .nav a.nav-blue:hover {{ background: #38bdf8; color: #05070c; border-color: #38bdf8; }}
    .nav a.nav-green:hover {{ background: #10b981; color: #041d12; border-color: #10b981; }}
    .nav a.nav-purple:hover {{ background: #a855f7; color: #05070c; border-color: #a855f7; }}
    .nav a.nav-lime:hover {{ background: #84cc16; color: #0b1402; border-color: #84cc16; }}
    .nav a.nav-excel:hover {{ background: #10b981; color: #041d12; border-color: #10b981; }}
    .nav button.nav-watch {{
      color: #fcd34d; font-family: inherit; font-size: 11.5px; font-weight: 700; cursor: pointer;
      background: rgba(245,158,11,.10); border: 1px solid rgba(245,158,11,.40); padding: 5px 11px; border-radius: 999px;
      transition: transform .14s ease, background .14s ease, border-color .14s ease, color .14s ease;
    }}
    .nav button.nav-watch:hover {{ transform: translateY(-1px); background: #f59e0b; color: #05070c; border-color: #f59e0b; }}
    .live-pill {{ font-size: 10px; font-weight: 700; padding: 3px 9px; border-radius: 999px; letter-spacing: 0.04em; }}
    .live-on {{ background: rgba(16,185,129,.14); color: #34d399; border: 1px solid rgba(16,185,129,.35); }}
    .live-close {{ background: rgba(245,158,11,.15); color: #fbbf24; border: 1px solid rgba(245,158,11,.4); }}
    .live-off {{ background: rgba(255,255,255,.05); color: #94a3b8; border: 1px solid var(--border); }}
    .xu-pill {{ font-family: "JetBrains Mono", monospace; font-size: 11px; font-weight: 700; padding: 3.5px 10px; border-radius: 999px; font-variant-numeric: tabular-nums; }}
    .xu-pos {{ background: rgba(16,185,129,.14); color: #34d399; border: 1px solid rgba(16,185,129,.35); }}
    .xu-neg {{ background: rgba(244,63,94,.14); color: #fb7185; border: 1px solid rgba(244,63,94,.35); }}
    .xu-flat {{ background: rgba(255,255,255,.06); color: #cbd5e1; border: 1px solid var(--border); }}
    .container {{ max-width: 1360px; margin: 0 auto; padding: 14px 16px 64px 16px; display: flex; flex-direction: column; gap: 16px; }}
    .warn {{ background: rgba(245,158,11,.09); border: 1px solid rgba(245,158,11,.35); color: #fbbf24; padding: 10px 14px; border-radius: 12px; font-size: 13px; }}
    .sec-div {{
      display: flex; align-items: center; gap: 10px; margin: 8px 0 -8px 2px;
      font-size: 10.5px; font-weight: 800; letter-spacing: 0.14em; text-transform: uppercase;
    }}
    .sec-div::before {{ content: ""; width: 7px; height: 7px; border-radius: 50%; background: currentColor; box-shadow: 0 0 10px currentColor; flex-shrink: 0; }}
    .sec-div::after {{ content: ""; flex: 1; height: 1px; background: linear-gradient(90deg, currentColor, transparent 80%); opacity: 0.28; }}
    .sec-div span {{ padding: 0; border: none; background: transparent; }}
    .panel {{
      background: var(--surface);
      border: 1px solid var(--border); border-top-width: 2px; border-radius: 18px; padding: 0 20px 18px 20px;
      box-shadow: 0 20px 50px rgba(0,0,0,.55), inset 0 1px 0 rgba(255,255,255,.05);
      scroll-margin-top: 112px;
      overflow: hidden;
    }}
    .phdr {{
      display: flex; justify-content: space-between; align-items: center; flex-wrap: wrap; gap: 10px;
      margin: 0 -20px 14px -20px; padding: 14px 20px;
      border-bottom: 1px solid var(--border);
    }}
    .ptitle {{ font-size: 16.5px; font-weight: 800; letter-spacing: -0.02em; color: #ffffff; }}
    .panel-ai {{ border-color: rgba(34,211,238,.24); border-top-color: #22d3ee; }}
    .panel-ai .phdr {{ background: linear-gradient(90deg, rgba(34,211,238,.12) 0%, rgba(12,15,22,.35) 60%); border-bottom-color: rgba(34,211,238,.18); }}
    .panel-ai .ptitle {{ color: #67e8f9; }}
    .panel-gold {{ border-color: rgba(245,158,11,.24); border-top-color: #f59e0b; }}
    .panel-gold .phdr {{ background: linear-gradient(90deg, rgba(245,158,11,.12) 0%, rgba(12,15,22,.35) 60%); border-bottom-color: rgba(245,158,11,.18); }}
    .panel-gold .ptitle {{ color: #fcd34d; }}
    .panel-orange {{ border-color: rgba(249,115,22,.24); border-top-color: #f97316; }}
    .panel-orange .phdr {{ background: linear-gradient(90deg, rgba(249,115,22,.12) 0%, rgba(12,15,22,.35) 60%); border-bottom-color: rgba(249,115,22,.18); }}
    .panel-orange .ptitle {{ color: #fdba74; }}
    .panel-blue {{ border-color: rgba(56,189,248,.24); border-top-color: #38bdf8; }}
    .panel-blue .phdr {{ background: linear-gradient(90deg, rgba(56,189,248,.12) 0%, rgba(12,15,22,.35) 60%); border-bottom-color: rgba(56,189,248,.18); }}
    .panel-blue .ptitle {{ color: #7dd3fc; }}
    .panel-green {{ border-color: rgba(16,185,129,.24); border-top-color: #10b981; }}
    .panel-green .phdr {{ background: linear-gradient(90deg, rgba(16,185,129,.12) 0%, rgba(12,15,22,.35) 60%); border-bottom-color: rgba(16,185,129,.18); }}
    .panel-green .ptitle {{ color: #6ee7b7; }}
    .panel-purple {{ border-color: rgba(168,85,247,.26); border-top-color: #a855f7; }}
    .panel-purple .phdr {{ background: linear-gradient(90deg, rgba(168,85,247,.12) 0%, rgba(12,15,22,.35) 60%); border-bottom-color: rgba(168,85,247,.20); }}
    .panel-purple .ptitle {{ color: #d8b4fe; }}
    .panel-lime {{ border-color: rgba(132,204,22,.26); border-top-color: #84cc16; }}
    .panel-lime .phdr {{ background: linear-gradient(90deg, rgba(132,204,22,.12) 0%, rgba(12,15,22,.35) 60%); border-bottom-color: rgba(132,204,22,.20); }}
    .panel-lime .ptitle {{ color: #bef264; }}
    .pmeta {{ font-size: 11.5px; color: var(--text-2); margin-top: 2px; }}
    .kpis {{ display: grid; grid-template-columns: repeat(auto-fit, minmax(122px, 1fr)); gap: 9px; margin-bottom: 14px; }}
    .kpi {{
      background: linear-gradient(180deg, rgba(20, 26, 39, 0.88) 0%, rgba(13, 17, 26, 0.92) 100%);
      border: 1px solid var(--border); border-radius: 12px; padding: 10px 13px;
      transition: border-color .15s ease, transform .15s ease;
    }}
    .kpi:hover {{ border-color: var(--border-hi); transform: translateY(-1px); }}
    .kpi-gold {{ background: rgba(245,158,11,.08); border-color: rgba(245,158,11,.28); }}
    .kl {{ font-size: 9.5px; text-transform: uppercase; letter-spacing: .07em; color: var(--muted); font-weight: 700; }}
    .kv {{ font-family: "JetBrains Mono", monospace; font-size: 19px; font-weight: 700; margin-top: 3px; color: #ffffff; }}
    .filters {{ display: flex; flex-wrap: wrap; gap: 6px; margin-bottom: 12px; }}
    .fbtn {{
      background: var(--surface-2); color: #cbd5e1; border: 1px solid var(--border);
      border-radius: 999px; padding: 5px 12px; font-size: 11.5px; font-weight: 600; cursor: pointer;
      transition: all .14s ease;
    }}
    .fbtn:hover {{ border-color: var(--border-hi); color: #ffffff; }}
    .fbtn.active {{ background: #f8fafc; color: #05070c; border-color: #f8fafc; }}
    .twrap {{ overflow-x: auto; border-radius: 13px; border: 1px solid rgba(255,255,255,.07); background: rgba(8, 10, 16, 0.92); }}
    .tbl {{ width: 100%; border-collapse: collapse; font-size: 13px; }}
    .tbl thead th {{
      text-align: left; padding: 10px 12px; font-size: 10px; font-weight: 700;
      letter-spacing: 0.07em; text-transform: uppercase;
      color: var(--muted); background: rgba(15, 19, 29, 0.96); border-bottom: 1px solid var(--border); white-space: nowrap;
    }}
    .tbl tbody td {{ padding: 10px 12px; border-bottom: 1px solid rgba(255,255,255,0.045); vertical-align: middle; white-space: nowrap; }}
    .tbl tbody tr:last-child td {{ border-bottom: none; }}
    .tbl tbody tr:hover {{ background: rgba(255,255,255,0.032); }}
    .row-gold {{ background: linear-gradient(90deg, rgba(16,185,129,.08) 0%, rgba(245,158,11,.03) 35%, transparent 100%) !important; }}
    .row-gold td:first-child {{ box-shadow: inset 3px 0 0 #10b981; }}
    .num {{ text-align: right !important; font-family: "JetBrains Mono", monospace; font-variant-numeric: tabular-nums; }}
    .sym-link {{ color: #fafafa; font-weight: 700; text-decoration: none; font-size: 13.5px; letter-spacing: 0.01em; }}
    .sym-link:hover {{ color: var(--cyan); text-decoration: underline; }}
    .sym-px {{
      display: inline-block; font-family: "JetBrains Mono", ui-monospace, monospace;
      font-size: 11px; font-weight: 700; font-variant-numeric: tabular-nums;
      color: #f1f5f9; background: rgba(255,255,255,.06); border: 1px solid rgba(255,255,255,.14);
      border-radius: 6px; padding: 1px 6px; margin-left: 5px; vertical-align: middle; line-height: 1.35;
    }}
    .sym-px.up {{ color: #6ee7b7; background: rgba(16,185,129,.11); border-color: rgba(16,185,129,.30); }}
    .sym-px.dn {{ color: #fda4af; background: rgba(244,63,94,.11); border-color: rgba(244,63,94,.30); }}
    .sym-top-row {{ display: inline-flex; align-items: center; gap: 2px; flex-wrap: nowrap; white-space: nowrap; }}
    .i10-sub-meta {{ display: flex; align-items: center; flex-wrap: wrap; gap: 4px 6px; margin-top: 4px; }}
    .i10-sub-meta .sec-tag, .i10-sub-meta .p52-chip {{ margin-left: 0; }}
    .rg-mini-btn {{
      background: rgba(34,211,238,.08); border: 1px solid rgba(34,211,238,.26); color: #67e8f9;
      border-radius: 6px; padding: 1px 4px; font-size: 10.5px; line-height: 1.2; cursor: pointer;
      margin-left: 5px; vertical-align: middle; transition: all .12s ease;
    }}
    .rg-mini-btn:hover {{ background: rgba(34,211,238,.24); border-color: #22d3ee; transform: scale(1.06); }}
    .i10-actions {{ display: flex; flex-wrap: wrap; gap: 8px; margin-top: 9px; padding-top: 9px; border-top: 1px solid rgba(255,255,255,.06); }}
    .rg-act-btn {{
      background: rgba(34,211,238,.12); border: 1px solid rgba(34,211,238,.38); color: #67e8f9;
      border-radius: 999px; padding: 4px 12px; font-size: 11.5px; font-weight: 700; cursor: pointer;
      font-family: inherit; transition: all .14s ease;
    }}
    .rg-act-btn:hover {{ background: #22d3ee; color: #05070c; border-color: #22d3ee; }}
    .wl-star-btn {{
      background: rgba(255,255,255,.05); border: 1px solid var(--border); color: #cbd5e1;
      border-radius: 999px; padding: 4px 11px; font-size: 11px; font-weight: 700; cursor: pointer;
      font-family: inherit; transition: all .14s ease; white-space: nowrap;
    }}
    .wl-star-btn:hover {{ border-color: rgba(245,158,11,.55); color: #fcd34d; }}
    .wl-star-btn.saved {{ background: rgba(245,158,11,.18); border-color: rgba(245,158,11,.55); color: #fcd34d; }}
    .wl-star-btn.wl-mini {{ padding: 1px 6px; font-size: 12px; line-height: 1.25; }}
    .dl-wrap {{
      margin-top: 14px; background: linear-gradient(135deg, rgba(16,185,129,.055) 0%, rgba(12,17,29,.92) 60%);
      border: 1px solid rgba(34,211,238,.20); border-radius: 13px; padding: 11px 13px;
    }}
    .dl-hdr {{ display: flex; justify-content: space-between; align-items: baseline; flex-wrap: wrap; gap: 4px 10px; font-size: 12.5px; font-weight: 800; color: #6ee7b7; margin-bottom: 9px; }}
    .dl-sub {{ font-size: 10.5px; font-weight: 500; color: #94a3b8; }}
    .dl-grid {{ display: grid; grid-template-columns: repeat(auto-fill, minmax(220px, 1fr)); gap: 9px; }}
    .dl-card {{
      background: rgba(7,10,17,.92); border: 1px solid var(--border); border-radius: 10px;
      padding: 9px 11px; cursor: pointer; transition: border-color .14s ease, transform .14s ease, background .14s ease;
    }}
    .dl-card:hover {{ border-color: rgba(34,211,238,.45); background: rgba(14,21,34,.96); transform: translateY(-1px); }}
    .dl-top {{ display: flex; justify-content: space-between; align-items: center; gap: 6px; margin-bottom: 5px; }}
    .dl-sym {{ color: #f8fafc; font-weight: 800; text-decoration: none; font-size: 13px; font-family: "JetBrains Mono", monospace; }}
    .dl-sym:hover {{ color: #22d3ee; text-decoration: underline; }}
    .dl-meta {{ display: flex; align-items: center; flex-wrap: wrap; gap: 5px 8px; font-size: 11.5px; margin-bottom: 4px; }}
    .dl-levels {{ display: flex; flex-direction: column; gap: 2px; font-size: 10.5px; color: #94a3b8; font-family: "JetBrains Mono", monospace; }}
    .dl-levels b {{ color: #e2e8f0; }}
    .delta-in {{ border-color: rgba(16,185,129,.35); background: rgba(16,185,129,.09); }}
    .wl-list {{ display: flex; flex-direction: column; gap: 6px; margin-top: 8px; }}
    .wl-row {{
      display: grid; grid-template-columns: minmax(115px, 1.2fr) minmax(90px, 1fr) minmax(105px, 1fr) minmax(110px, 1.1fr) auto;
      align-items: center; gap: 8px; padding: 9px 11px; border-radius: 10px;
      background: rgba(14,19,30,.92); border: 1px solid var(--border); cursor: pointer;
      transition: border-color .12s ease, background .12s ease; font-size: 12px;
    }}
    .wl-row:hover {{ border-color: rgba(34,211,238,.42); background: rgba(20,28,44,.95); }}
    @media (max-width: 640px) {{ .wl-row {{ grid-template-columns: 1fr auto; gap: 4px 8px; }} }}
    .wl-rm {{
      background: rgba(244,63,94,.12); border: 1px solid rgba(244,63,94,.3); color: #fda4af;
      border-radius: 7px; padding: 3px 8px; font-size: 11px; font-weight: 700; cursor: pointer;
    }}
    .wl-rm:hover {{ background: rgba(244,63,94,.28); color: #fff; }}
    .wl-clear-btn {{
      background: rgba(244,63,94,.10); border: 1px solid rgba(244,63,94,.32); color: #fda4af;
      border-radius: 999px; padding: 4px 10px; font-size: 11px; font-weight: 700; cursor: pointer;
    }}
    .wl-clear-btn:hover {{ background: rgba(244,63,94,.25); color: #fff; }}
    .wl-io-btn {{
      background: rgba(34,211,238,.10); border: 1px solid rgba(34,211,238,.32); color: #67e8f9;
      border-radius: 999px; padding: 4px 10px; font-size: 11px; font-weight: 700; cursor: pointer;
    }}
    .wl-io-btn:hover {{ background: rgba(34,211,238,.25); color: #fff; }}
    .p52-chip {{
      display: inline-block; font-family: "JetBrains Mono", monospace; font-size: 10px; font-weight: 700;
      background: rgba(255,255,255,.045); border: 1px solid var(--border); border-radius: 5px;
      padding: 0.5px 5px; margin-left: 4px; vertical-align: middle;
    }}
    .sepet-warn {{
      font-size: 12px; color: #fcd34d; background: rgba(245,158,11,.09);
      border: 1px solid rgba(245,158,11,.32); border-radius: 10px; padding: 7px 12px; margin-bottom: 10px;
    }}
    .pusu-wrap {{ border-color: rgba(245,158,11,.24); background: linear-gradient(135deg, rgba(245,158,11,.055) 0%, rgba(12,17,29,.92) 60%); }}
    .pusu-details {{ padding: 0; overflow: hidden; }}
    .pusu-sum {{
      display: flex; align-items: center; justify-content: space-between; flex-wrap: wrap; gap: 6px 12px;
      padding: 11px 14px; cursor: pointer; list-style: none; user-select: none;
      font-size: 12.5px; font-weight: 800; color: #fcd34d;
    }}
    .pusu-sum::-webkit-details-marker {{ display: none; }}
    .pusu-sum::after {{ content: "▾"; font-size: 12px; color: #fcd34d; margin-left: 6px; transition: transform .15s ease; }}
    .pusu-details[open] .pusu-sum::after {{ transform: rotate(180deg); }}
    .pusu-details[open] .pusu-sum {{ border-bottom: 1px solid rgba(245,158,11,.18); }}
    .pusu-body {{ padding: 10px 14px 13px; }}
    .pusu-tabs {{ display: flex; flex-wrap: wrap; gap: 6px; }}
    .price {{ font-weight: 700; color: #ffffff; }}
    .sub {{ font-size: 11px; color: var(--muted); margin-top: 2px; font-family: "Plus Jakarta Sans", sans-serif; }}
    .sub-t {{ font-size: 10.5px; color: var(--muted); font-family: "JetBrains Mono", monospace; font-weight: 500; }}
    .badge {{ display: inline-block; padding: 3px 9px; border-radius: 999px; font-size: 10.5px; font-weight: 700; letter-spacing: 0.02em; }}
    .b-gold {{ background: rgba(245,158,11,.14); color: #fbbf24; border: 1px solid rgba(245,158,11,.38); }}
    .b-dip {{ background: rgba(34,211,238,.12); color: #22d3ee; border: 1px solid rgba(34,211,238,.32); }}
    .b-ema {{ background: rgba(168,85,247,.14); color: #c084fc; border: 1px solid rgba(168,85,247,.34); }}
    .b-pb {{ background: rgba(16,185,129,.14); color: #34d399; border: 1px solid rgba(16,185,129,.35); }}
    .b-sqz {{ background: rgba(244,63,94,.14); color: #fb7185; border: 1px solid rgba(244,63,94,.36); }}
    .b-rs {{ background: rgba(236,72,153,.14); color: #f472b6; border: 1px solid rgba(236,72,153,.35); }}
    .b-div {{ background: rgba(45,212,191,.13); color: #2dd4bf; border: 1px solid rgba(45,212,191,.34); }}
    .b-lime {{ background: rgba(132,204,22,.14); color: #a3e635; border: 1px solid rgba(132,204,22,.38); }}
    .ana-tag {{ font-size: 10px; font-weight: 700; color: #fbbf24; background: rgba(245,158,11,.12); border: 1px solid rgba(245,158,11,.32); padding: 1px 6px; border-radius: 6px; margin-left: 4px; }}
    .dot-new {{ font-size: 11px; font-weight: 700; color: #34d399; }}
    .dot-prev {{ font-size: 11px; font-weight: 600; color: #fbbf24; }}
    .vol-hi {{ font-size: 11px; font-weight: 700; color: #fb923c; }}
    .empty, .empty-row {{ text-align: center; padding: 26px 14px !important; color: var(--muted); font-size: 13px; }}
    .multi-box {{ background: var(--surface-2); border: 1px solid rgba(245,158,11,.28); border-radius: 12px; padding: 13px 15px; margin-bottom: 14px; }}
    .multi-title {{ font-size: 12px; font-weight: 700; color: #fbbf24; margin-bottom: 9px; letter-spacing: 0.03em; }}
    .multi-grid {{ display: flex; flex-wrap: wrap; gap: 8px; }}
    .multi-chip {{ background: #07070a; border: 1px solid var(--border); border-radius: 8px; padding: 5px 10px; font-size: 12px; }}
    .multi-tfs {{ color: var(--muted); font-size: 11px; margin-left: 4px; }}
    .dk-grid {{ display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 14px; }}
    @media (max-width: 820px) {{ .dk-grid {{ grid-template-columns: 1fr; }} }}
    .dk-card {{ background: #070709; border: 1px solid var(--border); border-radius: 13px; overflow: hidden; }}
    .dk-twrap {{ overflow-x: auto; }}
    .dk-tbl {{ font-size: 12.5px; }}
    .dk-tbl thead th {{ padding: 9px 12px; font-size: 10.5px; }}
    .dk-tbl tbody td {{ padding: 9px 12px; }}
    .dk-chdr {{ display: flex; justify-content: space-between; align-items: center; padding: 10px 13px; background: var(--surface-2); font-size: 12px; font-weight: 700; letter-spacing: 0.03em; }}
    .dk-badge {{ font-family: "JetBrains Mono", monospace; font-size: 11px; font-weight: 700; padding: 2px 8px; border-radius: 999px; }}
    .dist-pos {{ color: #34d399; font-weight: 700; }}
    .dist-neg {{ color: #fb7185; font-weight: 700; }}
    .dist-flat {{ color: #a1a1aa; font-weight: 700; }}
    .excel-cta {{
      display: flex; justify-content: space-between; align-items: center; flex-wrap: wrap; gap: 14px;
      background: linear-gradient(135deg, rgba(16,185,129,.09) 0%, var(--surface) 60%);
      border: 1px solid rgba(16,185,129,.3); border-radius: 16px; padding: 20px 24px;
    }}
    .excel-btn {{
      display: inline-flex; align-items: center; gap: 8px;
      background: #10b981; color: #041d12 !important; text-decoration: none; font-weight: 800; font-size: 13.5px;
      padding: 11px 22px; border-radius: 10px; box-shadow: 0 8px 24px rgba(16,185,129,.22);
      transition: all .15s ease;
    }}
    .excel-btn:hover {{ background: #34d399; transform: translateY(-1px); }}
    .t5-score {{
      font-family: "JetBrains Mono", monospace; font-size: 18px; font-weight: 800;
      padding: 4px 13px; border-radius: 10px; border: 1.5px solid var(--cyan);
      background: #060608; font-variant-numeric: tabular-nums;
    }}
    .t5-score span {{ font-size: 11px; opacity: .65; margin-left: 1px; }}
    .t5-comment {{ font-size: 12.5px; color: #e4e4e7; margin-bottom: 5px; }}
    .t5-warn {{ font-size: 11.5px; color: #fbbf24; }}
    .oz-card {{
      background: linear-gradient(135deg, rgba(16,22,36,.95) 0%, rgba(10,14,23,.97) 100%);
      border: 1px solid var(--border); border-left: 3px solid #22d3ee;
      border-radius: 11px; padding: 10px 13px; margin-bottom: 10px;
    }}
    .oz-card.oz-ok {{ border-left-color: #10b981; border-color: rgba(16,185,129,.28); background: linear-gradient(135deg, rgba(16,185,129,.09) 0%, rgba(10,14,23,.97) 65%); }}
    .oz-card.oz-warn {{ border-left-color: #f59e0b; border-color: rgba(245,158,11,.28); background: linear-gradient(135deg, rgba(245,158,11,.08) 0%, rgba(10,14,23,.97) 65%); }}
    .oz-card.oz-bad {{ border-left-color: #f43f5e; border-color: rgba(244,63,94,.28); background: linear-gradient(135deg, rgba(244,63,94,.08) 0%, rgba(10,14,23,.97) 65%); }}
    .oz-card.oz-info {{ border-left-color: #22d3ee; border-color: rgba(34,211,238,.24); background: linear-gradient(135deg, rgba(34,211,238,.07) 0%, rgba(10,14,23,.97) 65%); }}
    .oz-ttl {{ font-size: 10px; font-weight: 800; letter-spacing: .07em; text-transform: uppercase; color: #94a3b8; margin-bottom: 4px; }}
    .oz-main {{ font-size: 13px; font-weight: 600; color: #f8fafc; line-height: 1.5; }}
    .oz-chips {{ display: flex; flex-wrap: wrap; gap: 5px; margin-top: 7px; }}
    .oz-chip {{
      font-size: 10.5px; font-weight: 700; color: #6ee7b7;
      background: rgba(16,185,129,.12); border: 1px solid rgba(16,185,129,.30);
      padding: 2px 8px; border-radius: 999px; white-space: nowrap;
    }}
    .oz-risk {{ font-size: 11.5px; color: #fcd34d; margin-top: 7px; padding-top: 6px; border-top: 1px solid rgba(255,255,255,.06); line-height: 1.45; }}
    .mkt-card {{
      border-radius: 14px;
      border: 1px solid var(--border); border-left-width: 3px;
      background: var(--surface);
      box-shadow: 0 12px 30px rgba(0,0,0,.42), inset 0 1px 0 rgba(255,255,255,.04);
      overflow: hidden;
    }}
    .mkt-guclu {{ border-color: rgba(16,185,129,.25); border-left-color: #10b981; background: linear-gradient(90deg, rgba(16,185,129,.08) 0%, var(--surface-solid) 38%); }}
    .mkt-bekle {{ border-color: rgba(245,158,11,.26); border-left-color: #f59e0b; background: linear-gradient(90deg, rgba(245,158,11,.08) 0%, var(--surface-solid) 38%); }}
    .mkt-zayif {{ border-color: rgba(244,63,94,.28); border-left-color: #f43f5e; background: linear-gradient(90deg, rgba(244,63,94,.09) 0%, var(--surface-solid) 38%); }}
    .mkt-bar {{
      display: flex; justify-content: space-between; align-items: center; flex-wrap: wrap; gap: 8px 12px;
      padding: 10px 16px; cursor: pointer; list-style: none; user-select: none;
    }}
    .mkt-bar::-webkit-details-marker {{ display: none; }}
    .mkt-bar-left {{ display: flex; align-items: center; flex-wrap: wrap; gap: 8px; }}
    .mkt-bar-right {{ display: flex; align-items: center; flex-wrap: wrap; gap: 8px; margin-left: auto; }}
    .mkt-title {{ font-size: 13px; font-weight: 800; letter-spacing: 0.02em; color: #f8fafc; }}
    .mkt-mini-stats {{ display: flex; align-items: center; flex-wrap: wrap; gap: 5px; }}
    .m-chip {{ background: rgba(7, 10, 17, 0.85); border: 1px solid var(--border); border-radius: 7px; padding: 2.5px 8px; font-size: 11px; color: #cbd5e1; white-space: nowrap; }}
    .mkt-score-pill {{ font-family: "JetBrains Mono", monospace; font-size: 13px; font-weight: 800; padding: 3px 10px; border-radius: 8px; border: 1px solid var(--cyan); background: rgba(6, 8, 14, 0.9); font-variant-numeric: tabular-nums; }}
    .mkt-score-pill span {{ font-size: 10px; opacity: .65; }}
    .mkt-toggle-lbl {{ font-size: 11px; font-weight: 700; color: #94a3b8; background: rgba(255,255,255,.04); border: 1px solid var(--border); padding: 3px 9px; border-radius: 999px; transition: all .14s ease; }}
    .mkt-bar:hover .mkt-toggle-lbl {{ border-color: var(--border-hi); color: #f8fafc; }}
    .mkt-card[open] .mkt-toggle-lbl::before {{ content: "▴ Gizle"; }}
    .mkt-card:not([open]) .mkt-toggle-lbl::before {{ content: "▾ Detay"; }}
    .mkt-body {{ padding: 12px 16px 14px 16px; border-top: 1px solid var(--border); background: rgba(6, 8, 14, 0.55); }}
    .mkt-grid {{ display: grid; grid-template-columns: repeat(auto-fit, minmax(155px, 1fr)); gap: 8px; margin-bottom: 10px; }}
    .mkt-box {{ background: rgba(11, 14, 22, 0.92); border: 1px solid var(--border); border-radius: 9px; padding: 8px 11px; font-size: 11.5px; }}
    .mkt-box span {{ display: block; font-size: 9.5px; color: var(--muted); text-transform: uppercase; letter-spacing: .06em; margin-bottom: 2px; }}
    .mkt-box b {{ font-family: "JetBrains Mono", monospace; font-size: 12px; color: #f8fafc; white-space: nowrap; }}
    .mkt-breadth {{
      margin-top: 9px; padding-top: 9px; border-top: 1px solid var(--border);
      display: flex; flex-direction: column; gap: 6px; font-size: 11.5px;
    }}
    .mkt-sec-row {{ display: flex; align-items: center; flex-wrap: wrap; gap: 6px; }}
    .mkt-blbl {{ font-size: 11px; font-weight: 700; color: var(--text-2); margin-right: 2px; }}
    .sec-pill {{ background: rgba(255,255,255,.04); border: 1px solid var(--border); border-radius: 999px; padding: 2px 9px; font-size: 11px; color: #cbd5e1; }}
    .sec-pill b {{ color: var(--cyan); font-family: "JetBrains Mono", monospace; margin-left: 3px; }}
    .sec-tag {{ display: inline-block; font-size: 10px; color: var(--text-2); background: rgba(255,255,255,.05); border: 1px solid var(--border); padding: 1px 6px; border-radius: 5px; margin-left: 4px; vertical-align: middle; }}
    .badge-new {{ display: inline-block; font-size: 9.5px; font-weight: 800; color: #052e16; background: #34d399; padding: 1px 6px; border-radius: 5px; margin-left: 4px; vertical-align: middle; letter-spacing: .03em; }}
    .sr-strip {{
      display: grid; grid-template-columns: repeat(4, minmax(0, 1fr));
      gap: 8px; margin-top: 10px; padding-top: 10px; border-top: 1px solid var(--border);
    }}
    @media (max-width: 960px) {{ .sr-strip {{ grid-template-columns: repeat(2, minmax(0, 1fr)); }} }}
    .t5-sr {{ margin-top: 0; margin-bottom: 10px; padding-top: 0; border-top: none; }}
    .rr-bar-wrap {{ display: flex; align-items: center; gap: 10px; margin: 4px 0 10px; }}
    .rr-lbl {{ font-size: 10.5px; font-family: "JetBrains Mono", monospace; font-weight: 600; white-space: nowrap; }}
    .rr-stop {{ color: #fb7185; }}
    .rr-tgt {{ color: #34d399; }}
    .rr-track {{ position: relative; flex: 1; height: 5px; border-radius: 99px; background: rgba(255,255,255,.08); }}
    .rr-fill {{ position: absolute; left: 0; top: 0; bottom: 0; border-radius: 99px; opacity: 0.72; }}
    .rr-dot {{ position: absolute; top: 50%; width: 9px; height: 9px; border-radius: 50%; transform: translate(-50%, -50%); border: 1.5px solid #09090b; box-shadow: 0 0 6px rgba(0,0,0,.6); }}
    .risk-pill {{ font-size: 11.5px; font-weight: 700; padding: 3px 10px; border-radius: 99px; border: 1px solid var(--border); background: rgba(255,255,255,.04); color: #e4e4e7; white-space: nowrap; }}
    .risk-guclu {{ border-color: rgba(16,185,129,.35); background: rgba(16,185,129,.10); color: #6ee7b7; }}
    .risk-bekle {{ border-color: rgba(245,158,11,.35); background: rgba(245,158,11,.10); color: #fcd34d; }}
    .risk-zayif {{ border-color: rgba(244,63,94,.35); background: rgba(244,63,94,.10); color: #fda4af; }}
    .sr-pill {{
      background: #070709; border: 1px solid var(--border); border-radius: 9px;
      padding: 6px 10px; font-size: 11.5px; color: #fafafa;
      font-family: "JetBrains Mono", monospace; white-space: nowrap;
      display: flex; align-items: center; gap: 5px; overflow: hidden;
    }}
    .sr-sup {{ border-color: rgba(16,185,129,.26); background: rgba(16,185,129,.05); }}
    .sr-res {{ border-color: rgba(244,63,94,.26); background: rgba(244,63,94,.05); }}
    .sr-lbl {{ font-family: "Plus Jakarta Sans", sans-serif; font-size: 10px; font-weight: 800; letter-spacing: .04em; color: var(--text-2); margin-right: 4px; }}
    .sr-sub {{ font-size: 10.5px; color: var(--text-2); font-weight: 500; }}
    .delta-bar {{
      background: var(--surface); border: 1px solid var(--border);
      border-radius: 12px; padding: 9px 14px; display: flex; flex-direction: column; gap: 7px;
    }}
    .delta-line {{ display: flex; align-items: center; flex-wrap: wrap; gap: 8px; }}
    .delta-lbl {{ font-size: 12px; font-weight: 700; }}
    .delta-chips {{ display: flex; flex-wrap: wrap; gap: 6px; }}
    .delta-chip {{ background: #070709; border: 1px solid rgba(16,185,129,.32); border-radius: 8px; padding: 3px 8px; font-size: 12px; }}
    .drop-details summary {{ cursor: pointer; font-size: 12px; color: #fb7185; font-weight: 600; list-style: none; }}
    .drop-details summary::-webkit-details-marker {{ display: none; }}
    .drop-list {{ margin-top: 7px; font-size: 12px; color: var(--text-2); line-height: 1.7; }}
    .drop-link {{ color: #a1a1aa; text-decoration: none; font-weight: 600; }}
    .drop-link:hover {{ color: #fb7185; text-decoration: underline; }}
    .veto-drawer {{
      margin-top: 14px; background: #070709; border: 1px solid var(--border);
      border-radius: 12px; padding: 11px 14px;
    }}
    .veto-drawer summary {{ cursor: pointer; font-size: 12.5px; font-weight: 700; color: #fbbf24; }}
    .acc-row {{ cursor: pointer; transition: background .12s ease; }}
    .acc-row:hover {{ background: rgba(34,211,238,.06) !important; }}
    .acc-btn {{ display: inline-block; font-size: 11px; font-weight: 700; color: #22d3ee; background: rgba(34,211,238,.08); border: 1px solid rgba(34,211,238,.28); padding: 3px 9px; border-radius: 999px; white-space: nowrap; }}
    .acc-toggle-all {{ background: var(--surface-2); color: #e4e4e7; border: 1px solid var(--border); border-radius: 999px; padding: 5px 12px; font-size: 11.5px; font-weight: 700; cursor: pointer; white-space: nowrap; }}
    .acc-toggle-all:hover {{ border-color: #22d3ee; color: #22d3ee; }}
    #i10tbl {{ width: 100%; }}
    #i10tbl thead th {{ padding: 9px 8px; font-size: 10px; }}
    #i10tbl tbody td {{ padding: 9px 8px; }}
    #i10tbl .acc-row td:nth-child(1) {{ width: 26px; padding-left: 10px; padding-right: 4px; }}
    #i10tbl .acc-row td:nth-child(2) {{ white-space: normal; min-width: 150px; }}
    #i10tbl .acc-row td:nth-child(5) {{ white-space: normal; max-width: 195px; }}
    #i10tbl .badge {{ padding: 2px 7px; font-size: 10px; }}
    #i10tbl .acc-det > td {{ padding: 8px 14px 14px 14px !important; background: #070a11 !important; border-bottom: 1px solid rgba(34,211,238,.14) !important; white-space: normal !important; overflow-wrap: anywhere; }}
    #i10tbl .sr-pill, #rg-modal .sr-pill {{ white-space: normal; flex-wrap: wrap; gap: 3px 5px; }}
    .hs-wrap {{ position: relative; flex: 0 1 250px; min-width: 195px; }}
    .hs-in-box {{
      display: flex; align-items: center; gap: 7px;
      background: rgba(15, 20, 31, 0.92); border: 1px solid rgba(34, 211, 238, 0.28);
      border-radius: 999px; padding: 4.5px 11px; transition: all .15s ease;
    }}
    .hs-in-box:focus-within {{ border-color: #22d3ee; box-shadow: 0 0 0 3px rgba(34, 211, 238, 0.14); background: #0c111d; }}
    .hs-inp {{
      background: transparent; border: none; outline: none; color: #f8fafc;
      font-family: "Plus Jakarta Sans", sans-serif; font-size: 12px; font-weight: 600; width: 100%;
    }}
    .hs-inp::placeholder {{ color: #64748b; font-weight: 500; }}
    .hs-kbd {{ font-family: "JetBrains Mono", monospace; font-size: 9.5px; color: #64748b; border: 1px solid rgba(255,255,255,.1); border-radius: 5px; padding: 1px 5px; white-space: nowrap; }}
    .hs-drop {{
      position: absolute; top: calc(100% + 7px); left: 0; right: 0; min-width: 300px;
      background: rgba(10, 13, 21, 0.98); border: 1px solid rgba(34, 211, 238, 0.26);
      border-radius: 14px; box-shadow: 0 24px 60px rgba(0,0,0,.78);
      backdrop-filter: blur(18px); z-index: 90; display: none; overflow: hidden;
    }}
    .hs-drop.open {{ display: block; }}
    .hs-drop-hdr {{ padding: 8px 12px 6px; font-size: 10px; font-weight: 700; letter-spacing: .07em; text-transform: uppercase; color: #64748b; border-bottom: 1px solid var(--border); }}
    .hs-chips {{ display: flex; flex-wrap: wrap; gap: 5px; padding: 9px 11px; }}
    .hs-chip {{
      font-family: "JetBrains Mono", monospace; font-size: 11px; font-weight: 700; color: #cbd5e1;
      background: rgba(255,255,255,.04); border: 1px solid var(--border); border-radius: 8px;
      padding: 4px 8px; cursor: pointer; transition: all .12s ease;
    }}
    .hs-chip:hover {{ background: rgba(34,211,238,.14); border-color: rgba(34,211,238,.45); color: #67e8f9; }}
    .hs-item {{
      display: flex; justify-content: space-between; align-items: center; gap: 8px;
      padding: 8px 12px; cursor: pointer; border-bottom: 1px solid rgba(255,255,255,.04); transition: background .1s ease;
    }}
    .hs-item:last-child {{ border-bottom: none; }}
    .hs-item:hover, .hs-item.active {{ background: rgba(34,211,238,.10); }}
    .hs-item-sym {{ font-family: "JetBrains Mono", monospace; font-size: 13px; font-weight: 800; color: #f8fafc; }}
    .hs-item-sec {{ font-size: 10.5px; color: #64748b; }}
    .hs-item-r {{ text-align: right; font-family: "JetBrains Mono", monospace; font-size: 11.5px; }}
    .rg-overlay {{
      position: fixed; inset: 0; z-index: 120;
      background: rgba(2, 4, 10, 0.78); backdrop-filter: blur(10px); -webkit-backdrop-filter: blur(10px);
      display: none; align-items: center; justify-content: center; padding: 16px;
    }}
    .rg-overlay.open {{ display: flex; }}
    .rg-modal {{
      width: 100%; max-width: 860px; max-height: 90vh; overflow-y: auto;
      background: #0b0f18; border: 1px solid rgba(34, 211, 238, 0.28);
      border-top: 2px solid #22d3ee; border-radius: 18px;
      box-shadow: 0 30px 80px rgba(0,0,0,.85), inset 0 1px 0 rgba(255,255,255,.06);
      padding: 18px 20px 18px 20px; position: relative;
    }}
    .rg-hdr {{
      display: flex; justify-content: space-between; align-items: flex-start; flex-wrap: wrap; gap: 12px;
      padding-bottom: 13px; margin-bottom: 13px; border-bottom: 1px solid var(--border);
    }}
    .rg-sym {{ font-size: 22px; font-weight: 800; letter-spacing: -0.02em; color: #ffffff; font-family: "JetBrains Mono", monospace; }}
    .rg-close {{
      background: rgba(255,255,255,.06); border: 1px solid var(--border); color: #cbd5e1;
      width: 32px; height: 32px; border-radius: 999px; font-size: 16px; cursor: pointer;
      display: inline-flex; align-items: center; justify-content: center; transition: all .14s ease;
    }}
    .rg-close:hover {{ background: rgba(244,63,94,.2); border-color: rgba(244,63,94,.5); color: #fda4af; }}
    .rg-tv-btn {{
      font-size: 11px; font-weight: 700; text-decoration: none; color: #7dd3fc;
      background: rgba(56,189,248,.10); border: 1px solid rgba(56,189,248,.32);
      padding: 3px 9px; border-radius: 999px; transition: all .14s ease;
    }}
    .rg-tv-btn:hover {{ background: #38bdf8; color: #05070c; }}
    .rg-vade-grid {{ display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 11px; margin-bottom: 12px; }}
    @media (max-width: 720px) {{ .rg-vade-grid {{ grid-template-columns: 1fr; }} }}
    .rg-vade-card {{
      background: linear-gradient(180deg, rgba(16, 22, 35, 0.96) 0%, rgba(11, 15, 24, 0.96) 100%);
      border: 1px solid var(--border); border-radius: 13px; padding: 13px 14px;
      font-family: "Plus Jakarta Sans", -apple-system, sans-serif;
      font-size: 13px; color: #e2e8f0; line-height: 1.58;
    }}
    .rg-vade-card.kv {{ border-top: 2px solid #22d3ee; }}
    .rg-vade-card.ov {{ border-top: 2px solid #10b981; }}
    .rg-vade-hdr {{ display: flex; justify-content: space-between; align-items: center; gap: 8px; margin-bottom: 8px; }}
    .rg-vade-ttl {{ font-size: 11px; font-weight: 800; letter-spacing: .06em; text-transform: uppercase; }}
    .rg-vade-card.kv .rg-vade-ttl {{ color: #67e8f9; }}
    .rg-vade-card.ov .rg-vade-ttl {{ color: #6ee7b7; }}
    .rg-vade-badge {{ font-family: "JetBrains Mono", monospace; font-size: 11px; font-weight: 700; padding: 2px 8px; border-radius: 999px; border: 1px solid var(--border); }}
    .rg-vbar {{ height: 6px; border-radius: 99px; background: rgba(255,255,255,.07); overflow: hidden; margin-bottom: 9px; }}
    .rg-vbar-fill {{ height: 100%; border-radius: 99px; transition: width .25s ease; }}
    .rg-sig-row {{ display: flex; flex-wrap: wrap; gap: 5px; margin-bottom: 9px; }}
    .rg-sig {{ font-family: "JetBrains Mono", monospace; font-size: 10.5px; font-weight: 700; padding: 2.5px 7.5px; border-radius: 7px; border: 1px solid var(--border); }}
    .rg-sig.ok {{ background: rgba(16,185,129,.14); color: #6ee7b7; border-color: rgba(16,185,129,.35); }}
    .rg-sig.mid {{ background: rgba(245,158,11,.14); color: #fcd34d; border-color: rgba(245,158,11,.35); }}
    .rg-sig.no {{ background: rgba(244,63,94,.12); color: #fda4af; border-color: rgba(244,63,94,.30); }}
    .rg-rsi-wrap {{ margin-bottom: 9px; }}
    .rg-rsi-top {{ display: flex; justify-content: space-between; font-size: 10.5px; color: #94a3b8; margin-bottom: 3px; font-family: "JetBrains Mono", monospace; }}
    .rg-rsi-track {{
      position: relative; height: 6px; border-radius: 99px;
      background: linear-gradient(90deg, rgba(56,189,248,.65) 0%, rgba(56,189,248,.65) 30%, rgba(244,63,94,.55) 30%, rgba(244,63,94,.55) 50%, rgba(16,185,129,.7) 50%, rgba(16,185,129,.7) 70%, rgba(245,158,11,.75) 70%, rgba(245,158,11,.75) 100%);
    }}
    .rg-rsi-dot {{
      position: absolute; top: 50%; width: 10px; height: 10px; border-radius: 50%;
      background: #ffffff; border: 2px solid #0b0f18; transform: translate(-50%, -50%);
      box-shadow: 0 0 8px rgba(255,255,255,.8);
    }}
    .rg-bullets {{ margin: 0; padding: 0; list-style: none; display: flex; flex-direction: column; gap: 5px; }}
    .rg-bullets li {{ position: relative; padding-left: 13px; color: #e2e8f0; font-size: 12.8px; line-height: 1.55; }}
    .rg-bullets li::before {{ content: "•"; position: absolute; left: 0; color: #64748b; font-weight: 800; }}
    .rg-lad-box {{
      background: linear-gradient(180deg, rgba(13, 18, 30, 0.95) 0%, rgba(8, 11, 18, 0.98) 100%);
      border: 1px solid var(--border); border-radius: 13px; padding: 10px 13px; margin-bottom: 12px;
    }}
    .rg-lad-hdr {{ display: flex; justify-content: space-between; align-items: center; flex-wrap: wrap; gap: 8px; font-size: 10.5px; font-weight: 800; letter-spacing: .06em; text-transform: uppercase; color: #94a3b8; margin-bottom: 7px; }}
    .rg-lad-52 {{ display: inline-flex; align-items: center; gap: 6px; font-family: "JetBrains Mono", monospace; font-size: 10px; font-weight: 600; color: #94a3b8; text-transform: none; letter-spacing: 0; }}
    .rg-lad-52-tr {{ position: relative; width: 64px; height: 5px; border-radius: 99px; background: linear-gradient(90deg, rgba(244,63,94,.45), rgba(245,158,11,.45), rgba(16,185,129,.55)); }}
    .rg-lad-52-dot {{ position: absolute; top: 50%; width: 8px; height: 8px; border-radius: 50%; background: #fff; border: 1.5px solid #0b0f18; transform: translate(-50%, -50%); box-shadow: 0 0 6px rgba(255,255,255,.7); }}
    .rg-lad-note {{ font-size: 11.5px; font-weight: 600; padding: 5.5px 9px; border-radius: 8px; margin-bottom: 7px; border: 1px solid var(--border); background: rgba(255,255,255,.03); color: #cbd5e1; }}
    .rg-lad-note.warn {{ border-color: rgba(245,158,11,.35); background: rgba(245,158,11,.08); color: #fcd34d; }}
    .rg-lad-note.ok {{ border-color: rgba(16,185,129,.35); background: rgba(16,185,129,.08); color: #6ee7b7; }}
    .rg-lad-note.info {{ border-color: rgba(56,189,248,.32); background: rgba(56,189,248,.08); color: #7dd3fc; }}
    .rg-lad-list {{ display: flex; flex-direction: column; gap: 4px; }}
    .rg-lad-row {{
      display: grid; grid-template-columns: 225px 1fr 142px; align-items: center; gap: 10px;
      padding: 5px 10px; border-radius: 8px; background: rgba(255,255,255,.022); border: 1px solid rgba(255,255,255,.04);
      font-size: 12px;
    }}
    .rg-lad-row.above {{ border-left: 2px solid rgba(244,63,94,.35); }}
    .rg-lad-row.below {{ border-left: 2px solid rgba(16,185,129,.35); }}
    .rg-lad-row.conf {{ background: rgba(168,85,247,.07); border-color: rgba(168,85,247,.28); }}
    .rg-lad-row.band {{ background: rgba(16,185,129,.07); border-color: rgba(16,185,129,.30); }}
    @media (max-width: 760px) {{
      .hs-drop {{ left: auto; right: 0; max-width: calc(100vw - 24px); }}
    }}
    @media (max-width: 560px) {{
      .rg-lad-row {{ grid-template-columns: minmax(0, 1fr) auto; gap: 4px 8px; padding: 6px 8px; font-size: 11px; }}
      .rg-lad-bar {{ display: none; }}
      .hs-drop {{ min-width: 0; width: calc(100vw - 24px); max-width: 340px; }}
    }}
    .rg-lad-row.now {{
      background: linear-gradient(90deg, rgba(34,211,238,.14) 0%, rgba(16,185,129,.08) 100%);
      border-color: rgba(34,211,238,.42); box-shadow: 0 0 14px rgba(34,211,238,.10);
      padding: 6.5px 10px;
    }}
    .rg-lad-name {{ display: flex; align-items: center; gap: 5px; font-weight: 700; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }}
    .rg-lad-tag {{ font-size: 9.5px; font-weight: 600; color: #94a3b8; background: rgba(255,255,255,.06); padding: 1px 5px; border-radius: 4px; flex-shrink: 0; }}
    .rg-lad-bar {{ height: 5px; border-radius: 99px; background: rgba(255,255,255,.05); overflow: hidden; }}
    .rg-lad-fill {{ height: 100%; border-radius: 99px; opacity: 0.85; }}
    .rg-lad-val {{ text-align: right; font-family: "JetBrains Mono", monospace; font-weight: 700; white-space: nowrap; }}
    .rg-lad-pct {{ font-size: 10.5px; font-weight: 600; margin-left: 5px; }}
    .rg-pillars {{ display: grid; grid-template-columns: repeat(3, minmax(0, 1fr)); gap: 8px; margin: 10px 0 8px; }}
    @media (max-width: 640px) {{ .rg-pillars {{ grid-template-columns: 1fr; }} }}
    .rg-pil {{ background: rgba(12, 16, 26, 0.9); border: 1px solid var(--border); border-radius: 10px; padding: 8px 10px; }}
    .rg-pil-top {{ display: flex; justify-content: space-between; font-size: 11px; color: #cbd5e1; margin-bottom: 5px; font-weight: 600; }}
    .rg-pil-top b {{ font-family: "JetBrains Mono", monospace; color: #fff; }}
    .rg-pil-bar {{ height: 5px; border-radius: 99px; background: rgba(255,255,255,.07); overflow: hidden; }}
    .rg-pil-fill {{ height: 100%; border-radius: 99px; }}
    .rg-foot {{ margin-top: 12px; padding-top: 9px; border-top: 1px solid var(--border); font-size: 11px; color: #64748b; display: flex; justify-content: space-between; flex-wrap: wrap; gap: 6px; }}
    .footer {{ text-align: center; font-size: 11.5px; color: var(--muted); padding-top: 8px; }}
    @media (max-width: 640px) {{
      .topbar {{ position: static; padding: 9px 12px; }}
      .container {{ padding: 10px 10px 48px; gap: 12px; }}
      .panel {{ padding: 0 12px 14px; border-radius: 14px; scroll-margin-top: 16px; }}
      .phdr {{ margin: 0 -12px 10px; padding: 11px 12px; }}
      .tbl thead th, .tbl tbody td {{ padding: 8px 8px; font-size: 12px; }}
      .sym-px {{ font-size: 10px; padding: 0.5px 5px; margin-left: 4px; }}
    }}
  </style>
</head>
<body>
  <div class="topbar">
    <div class="topbar-in">
      <div class="brand">
        <span>📡</span><span class="brand-txt">FATHERPRO</span> {bist100_rozet} {seans_rozet}
        <span style="font-size:11.5px;font-weight:500;color:#64748b;">🕒 {tr_time}</span>
        <button id="upd-pill" type="button" onclick="reloadFresh()" style="display:none;background:rgba(16,185,129,.16);color:#34d399;border:1px solid rgba(16,185,129,.42);border-radius:999px;padding:3px 10px;font-size:10.5px;font-weight:700;cursor:pointer;">🔄 Yeni tarama hazır — Yenile</button>
      </div>
      <div class="hs-wrap" id="hs-wrap">
        <div class="hs-in-box">
          <span style="font-size:12px;opacity:.75;">🔍</span>
          <input id="hs-inp" class="hs-inp" type="text" autocomplete="off" spellcheck="false" placeholder="Hisse Röntgeni (THYAO, ASELS...)" />
          <span class="hs-kbd">Ctrl K</span>
        </div>
        <div class="hs-drop" id="hs-drop"></div>
      </div>
      <div class="nav">
        <a href="#ilk10" class="nav-ai">🧠 FATHERPRO İLK10 ({ilk10_hazir_n}+{ilk10_izle_n})</a>
        <a href="#dusen" class="nav-orange">📊 Düşen Kırılımı ({dk_toplam_hits})</a>
        <a href="#ana" class="nav-blue">🚀 Dip &amp; EMA ({ana_n})</a>
        <a href="#td" class="nav-green">🎯 TD Sequential ({len(td_sonuclar)})</a>
        <a href="#karma" class="nav-purple">🧪 Karma Tarama ({ek_n})</a>
        <a href="#malibaba" class="nav-lime">🔥 MALİBABA ({mb_n})</a>
        <button type="button" class="nav-watch" id="wl-nav-btn" onclick="openWatchlist()">⭐ Takibim (<span id="wl-cnt">0</span>)</button>
        <a href="{GSHEET_WEB_URL}" target="_blank" rel="noopener noreferrer" class="nav-excel">📗 Excel ↗</a>
      </div>
    </div>
  </div>

  <div class="container">
    {uyari}

    <!-- -1) BIST 100 (XU100) KOMPAKT PİYASA REJİMİ ŞERİDİ (AÇILIR-KAPANIR DETAY) -->
    <details class="mkt-card {'mkt-guclu' if xu100_info['rejim_kod']=='GUCLU' else ('mkt-zayif' if xu100_info['rejim_kod']=='ZAYIF' else 'mkt-bekle')}">
      <summary class="mkt-bar">
        <div class="mkt-bar-left">
          <span class="mkt-title">🏛️ BIST 100</span>
          <span class="badge {'b-pb' if xu100_info['rejim_kod']=='GUCLU' else ('b-sqz' if xu100_info['rejim_kod']=='ZAYIF' else 'b-gold')}">{xu100_info['rejim']}</span>
          <span class="risk-pill {'risk-guclu' if xu100_info['rejim_kod']=='GUCLU' else ('risk-zayif' if xu100_info['rejim_kod']=='ZAYIF' else 'risk-bekle')}">{'🟢 Risk %80–100' if xu100_info['rejim_kod']=='GUCLU' else ('🔴 Risk %25–30' if xu100_info['rejim_kod']=='ZAYIF' else '🟡 Risk %50')}</span>
        </div>
        <div class="mkt-bar-right">
          {breadth_inline_html}
          <span class="mkt-score-pill" style="border-color:{'#34d399' if xu100_info['skor']>=70 else ('#f87171' if xu100_info['skor']<45 else '#fbbf24')};color:{'#34d399' if xu100_info['skor']>=70 else ('#f87171' if xu100_info['skor']<45 else '#fbbf24')};">{xu100_info['skor']}<span>/100</span></span>
          <span class="mkt-toggle-lbl"></span>
        </div>
      </summary>
      <div class="mkt-body">
        {xu_oz_card_html}
        <div id="xu-rg-slot"></div>
        {xu_pil_html}
        {breadth_bars_html}
        {sektor_bolum_html}
      </div>
    </details>

    {delta_html}

    <!-- 0) TEK BİRLEŞİK AÇILIR-KAPANIR PANEL: FATHERPRO İLK10 -->
    <div class="sec-div" style="color:#22d3ee;"><span>01 · FATHERPRO İLK10</span></div>
    <section class="panel panel-ai" id="ilk10">
      <div class="phdr">
        <div>
          <div class="ptitle">🧠 FATHERPRO İLK10</div>
          <div class="pmeta">🟢 Alım Hazır: <b>{ilk10_hazir_n}</b> · 🟡 İzleme: <b>{ilk10_izle_n}</b> · Satıra tıkla, detay açılsın · Veto: <b>L:{veto_ozet['likidite']} · U:{veto_ozet['uzaklik']} · D:{veto_ozet['direnc']} · T:{veto_ozet['tavan']} · St:{veto_ozet.get('satis', 0)} · Tr:{veto_ozet.get('trend', 0)} · E:{veto_ozet.get('endeks', 0)} · S:{veto_ozet.get('skor', 0)}</b></div>
        </div>
        <button class="acc-toggle-all" type="button" onclick="toggleAllIlk10(this)">▾ Tümünü Aç</button>
      </div>
      {sepet_uyari_html}
      {ilk10_tablo}
      {pusu_html}
      {veto_drawer_html}
    </section>

    <!-- 1) DÜŞEN KIRILIMI -->
    <div class="sec-div" style="color:#f97316;"><span>02 · DÜŞEN KIRILIMI</span></div>
    <section class="panel panel-orange" id="dusen">
      <div class="phdr">
        <div class="ptitle">📊 BIST DÜŞEN KIRILIMI TARAMA PANELİ</div>
        <div class="pmeta">Retest: {"Açık" if INCLUDE_RETEST else "Kapalı"} · Orijinal FatherPro Ayarı · Maks. Uzaklık: ±{MAX_DIST}%</div>
      </div>
      {multi_html}
      <div class="dk-grid">
        {dk_card("1 SAATLİK (1S)", "#38bdf8", dk_results["1S"], "D")}
        {dk_card("4 SAATLİK (4S)", "#a78bfa", dk_results["4S"], "D")}
        {dk_card("GÜNLÜK (1G)", "#34d399", dk_results["GÜNLÜK"], "D")}
        {dk_card("HAFTALIK (1H · Hafta içi)" if hafta_ici_gecici else "HAFTALIK (1H)", "#fbbf24", dk_results["HAFTALIK"], "D")}
      </div>
    </section>

    <!-- 2) ANA TARAMA: DİP TARAMA + EMA SIKIŞMA -->
    <div class="sec-div" style="color:#38bdf8;"><span>03 · DİP TARAMA &amp; EMA SIKIŞMA</span></div>
    <section class="panel panel-blue" id="ana">
      <div class="phdr">
        <div class="ptitle">🚀 ANA TARAMA: DİP TARAMA &amp; EMA SIKIŞMA (4 SAAT)</div>
        <div class="pmeta">Taranan: {toplam_hisse} Hisse · Süre: {gecen_sure:.1f} sn · XU100 (20B): {xu100_20b:+.1f}%</div>
      </div>
      <div class="kpis">
        <div class="kpi"><div class="kl">Ana Sinyal</div><div class="kv">{ana_n}</div></div>
        <div class="kpi kpi-gold"><div class="kl" style="color:#fcd34d;">⭐ Çifte Onay</div><div class="kv" style="color:#fcd34d;">{cifte_n}</div></div>
        <div class="kpi"><div class="kl">📉 Dip Tarama</div><div class="kv" style="color:#38bdf8;">{dip_n}</div></div>
        <div class="kpi"><div class="kl">⚡ EMA Sıkışma</div><div class="kv" style="color:#c4b5fd;">{ema_n}</div></div>
        <div class="kpi"><div class="kl">● Yeni Sinyal</div><div class="kv" style="color:#34d399;">{yeni_n}</div></div>
      </div>
      {ana_tablo}
    </section>

    <!-- 3) TD SEQUENTIAL -->
    <div class="sec-div" style="color:#10b981;"><span>04 · TD SEQUENTIAL</span></div>
    <section class="panel panel-green" id="td">
      <div class="phdr">
        <div class="ptitle">🎯 TD SEQUENTIAL BIST TARAMA SONUÇLARI (GÜNLÜK &amp; HAFTALIK)</div>
        <div class="pmeta">Kriter: T-AL &amp; 9-13-9 İdeal Alış · Recycle: {"Açık" if USE_RECYCLE else "Kapalı"} · Tamamlanan Günlük: {tamamlanan_gun}</div>
      </div>
      <div class="kpis">
        <div class="kpi"><div class="kl">Günlük Veri</div><div class="kv">{td_ok_1d}/{toplam_hisse}</div></div>
        <div class="kpi"><div class="kl">Haftalık Veri</div><div class="kv">{td_ok_1w}/{toplam_hisse}</div></div>
        <div class="kpi"><div class="kl">Günlük Sinyal</div><div class="kv" style="color:#34d399;">{td_gunluk_n}</div></div>
        <div class="kpi"><div class="kl">Haftalık Sinyal</div><div class="kv" style="color:#c4b5fd;">{td_haftalik_n}</div></div>
      </div>
      <div class="twrap">
        <table class="tbl">
          <thead><tr>
            <th>#</th><th>HİSSE</th><th>PERİYOT</th><th>SİNYAL</th>
            <th class="num">TARAMA / GÜNCEL</th><th class="num">KURULUM STOP ALT</th><th class="num">SAYIM STOP ALT</th><th>TARAMA SAATİ</th>
          </tr></thead>
          <tbody>{td_rows}</tbody>
        </table>
      </div>
    </section>

    <!-- 4) KARMA TARAMA -->
    <div class="sec-div" style="color:#a855f7;"><span>05 · KARMA TARAMA</span></div>
    <section class="panel panel-purple" id="karma">
      <div class="phdr">
        <div class="ptitle">🧪 KARMA TARAMA (4S + GÜNLÜK)</div>
        <div class="pmeta">DİPBOOM (1G) · Günlük VCP · 1G Üçlü Uyanış (Haftalık T3 + E34/T3/ST) · Pullback · Squeeze · Lider RS · Akıllı Dip (1A ≤%30 Filtreli)</div>
      </div>
      <div class="kpis">
        <div class="kpi"><div class="kl">Toplam Aday</div><div class="kv">{ek_n}</div></div>
        <div class="kpi"><div class="kl">💥 DİPBOOM (1G)</div><div class="kv" style="color:#fb7185;">{dipboom_n}</div></div>
        <div class="kpi"><div class="kl">💎 VCP (1G)</div><div class="kv" style="color:#22d3ee;">{vcp_n}</div></div>
        <div class="kpi"><div class="kl">⚡ 1G Üçlü Uyanış</div><div class="kv" style="color:#fbbf24;">{uclu_n}</div></div>
        <div class="kpi"><div class="kl">📈 Pullback</div><div class="kv" style="color:#34d399;">{pb_n}</div></div>
        <div class="kpi"><div class="kl">💣 Squeeze</div><div class="kv" style="color:#fb923c;">{sqz_n}</div></div>
        <div class="kpi"><div class="kl">🚀 Lider RS</div><div class="kv" style="color:#f472b6;">{rs_n}</div></div>
        <div class="kpi"><div class="kl">🧲 Akıllı Dip</div><div class="kv" style="color:#2dd4bf;">{div_n}</div></div>
        <div class="kpi kpi-gold"><div class="kl" style="color:#fcd34d;">🔥 Çoklu 2+</div><div class="kv" style="color:#fcd34d;">{coklu_n}</div></div>
      </div>
      {ek_tablo}
    </section>

    <!-- 5) MALİBABA PANELİ -->
    <div class="sec-div" style="color:#84cc16;"><span>06 · MALİBABA</span></div>
    <section class="panel panel-lime" id="malibaba">
      <div class="phdr">
        <div class="ptitle">🔥 MALİBABA PRO · 1G EMA34 TAZE KALKIŞ &amp; SKORLAMA (-%0.5 .. +%3.5)</div>
        <div class="pmeta">Skor (100): <b>MACD AL (20) · RS+ (20) · Diğer Panel Onayı (20) · RVOL ≥0.9x (15) · R:R ≥2R (15) · EMA50 Açık/Üstü (10)</b> · Günlük ≤+%{MALIBABA_MAX_GUNLUK_PCT:g}</div>
      </div>
      <div class="kpis">
        <div class="kpi"><div class="kl">Toplam Aday</div><div class="kv" style="color:#a3e635;">{mb_n}</div></div>
        <div class="kpi kpi-gold"><div class="kl" style="color:#a3e635;">🔥 A+ (≥75)</div><div class="kv" style="color:#a3e635;">{mb_aplus_n}</div></div>
        <div class="kpi"><div class="kl">⭐ Diğer Onaylı</div><div class="kv" style="color:#fcd34d;">{mb_onay_n}</div></div>
        <div class="kpi"><div class="kl">🟢 Yeni Kırdı</div><div class="kv" style="color:#34d399;">{mb_yeni_kir_n}</div></div>
        <div class="kpi"><div class="kl">◆ Çizgide</div><div class="kv" style="color:#fbbf24;">{mb_cizgi_n}</div></div>
        <div class="kpi"><div class="kl">MACD AL</div><div class="kv" style="color:#34d399;">{mb_macd_n}</div></div>
        <div class="kpi"><div class="kl">RS+ (20G)</div><div class="kv" style="color:#38bdf8;">{mb_rs_n}</div></div>
        <div class="kpi"><div class="kl">EMA200 Üstü</div><div class="kv" style="color:#c084fc;">{mb_e200_n}</div></div>
      </div>
      {mb_tablo}
    </section>

    <!-- 6) GOOGLE E-TABLO PERFORMANS TAKİP BUTONU -->
    <div class="excel-cta">
      <div>
        <div style="font-size:16px;font-weight:800;color:#f8fafc;">📊 FATHERPRO Canlı Excel Performans Takip Tablosu</div>
        <div style="font-size:12.5px;color:#94a3b8;margin-top:3px;">
          6 tarama grubu kendi sekmesinde (FATHERPRO_ILK10 dahil) · 18:27 resmi gün sonu kapanışında otomatik kayıt · Canlı fiyat &amp; % fark takibi
        </div>
      </div>
      <a class="excel-btn" href="{GSHEET_WEB_URL}" target="_blank" rel="noopener noreferrer">
        📗 Excel Takip Sayfasını Aç ↗
      </a>
    </div>

    <div class="footer">
      FATHERPRO TARAMA MERKEZİ · Hafta içi 30 dk + 18:27 resmi kapanış · Tüm grafikler Günlük açılır<br />
      <span style="opacity:0.85;">Veri Kapsama ({kapsama['kaynak_kod']}): 1S {kapsama['ok_1h']}/{kapsama['toplam']} · 4S {kapsama['ok_4h']}/{kapsama['toplam']} · 1G {kapsama['ok_1d']}/{kapsama['toplam']} · TV Fiyat {kapsama['tv_n']}/{kapsama['toplam']}</span>
    </div>
  </div>

  <div class="rg-overlay" id="rg-overlay" onclick="if(event.target===this)closeRontgen()">
    <div class="rg-modal" id="rg-modal" role="dialog" aria-modal="true" aria-label="FATHERPRO Hisse Röntgeni"></div>
  </div>

  <div class="rg-overlay" id="wl-overlay" onclick="if(event.target===this)closeWatchlist()">
    <div class="rg-modal" id="wl-modal" role="dialog" aria-modal="true" aria-label="FATHERPRO Takip Listem" style="max-width:760px;"></div>
  </div>

  <script>
    var RG_DATA = null;
    var RG_PROMISE = null;
    var RG_SEL_IDX = -1;
    var RG_CUR_LIST = [];
    var RG_VER = "{int(time.time())}";
    var PAGE_UPDATED = {json.dumps(tr_time)};
    var XU100_RG = {xu100_rg_json};
    var HAS_NEW_DATA = false;
    var RG_QUICK = ["THYAO", "ASELS", "GARAN", "TUPRS", "BIMAS", "EREGL", "KCHOL", "AKBNK"];

    function isUserBusy() {{
      var ov = document.getElementById('rg-overlay');
      if (ov && ov.classList.contains('open')) return true;
      var wov = document.getElementById('wl-overlay');
      if (wov && wov.classList.contains('open')) return true;
      var dr = document.getElementById('hs-drop');
      if (dr && dr.classList.contains('open')) return true;
      var inp = document.getElementById('hs-inp');
      if (inp && document.activeElement === inp) return true;
      var openDet = document.querySelector('#i10tbl .acc-det[style*="table-row"]');
      if (openDet) return true;
      if (document.querySelector('details.mkt-card[open], details.veto-drawer[open], details.drop-details[open], details.pusu-details[open]')) return true;
      return false;
    }}

    function reloadFresh() {{
      location.replace(location.pathname + '?v=' + Date.now() + (location.hash || ''));
    }}

    function checkFreshData() {{
      if (document.visibilityState && document.visibilityState !== 'visible') return;
      fetch('state.json?t=' + Date.now(), {{ cache: 'no-cache' }})
        .then(function(r) {{ return r.ok ? r.json() : null; }})
        .then(function(d) {{
          if (!d || !d.updated_at || d.updated_at === PAGE_UPDATED) return;
          HAS_NEW_DATA = true;
          var pill = document.getElementById('upd-pill');
          if (pill) {{
            pill.textContent = '🔄 Yeni tarama (' + d.updated_at.slice(-5) + ') — Yenile';
            pill.style.display = 'inline-block';
          }}
        }})
        .catch(function() {{}});
    }}
    setInterval(checkFreshData, 60000);

    function escH(s) {{
      return String(s == null ? '' : s)
        .replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;')
        .replace(/"/g, '&quot;').replace(/'/g, '&#39;');
    }}

    function normSym(s) {{
      return String(s || '').trim()
        .replace(/[İiı]/g, 'I').replace(/[Şş]/g, 'S').replace(/[Ğğ]/g, 'G')
        .replace(/[Üü]/g, 'U').replace(/[Öö]/g, 'O').replace(/[Çç]/g, 'C')
        .toUpperCase();
    }}

    function ensureAnalizData() {{
      if (RG_DATA) return Promise.resolve(RG_DATA);
      if (RG_PROMISE) return RG_PROMISE;
      RG_PROMISE = fetch('analiz.json?t=' + RG_VER, {{ cache: 'no-cache' }})
        .then(function(r) {{ if (!r.ok) throw new Error('HTTP ' + r.status); return r.json(); }})
        .then(function(d) {{
          RG_DATA = d;
          var inp = document.getElementById('hs-inp');
          if (inp && d && d.count) inp.placeholder = 'Hisse Röntgeni (' + d.count + ' BIST)...';
          return d;
        }})
        .catch(function(err) {{
          RG_PROMISE = null;
          console.error('analiz.json yuklenemedi:', err);
          return null;
        }});
      return RG_PROMISE;
    }}

    function closeSearchDrop() {{
      var dr = document.getElementById('hs-drop');
      if (dr) dr.classList.remove('open');
      RG_SEL_IDX = -1;
    }}

    function renderSearchDrop(rawQ) {{
      var dr = document.getElementById('hs-drop');
      if (!dr) return;
      if (!RG_DATA || !RG_DATA.items) {{
        dr.innerHTML = '<div class="hs-drop-hdr">⏳ BIST analiz verisi yükleniyor...</div>';
        dr.classList.add('open');
        ensureAnalizData().then(function(d) {{
          if (!d || !d.items) {{
            dr.innerHTML = '<div class="hs-drop-hdr" style="color:#fb7185;">⚠️ Analiz verisi yüklenemedi. Tekrar dene.</div>';
            return;
          }}
          renderSearchDrop(document.getElementById('hs-inp').value);
        }});
        return;
      }}
      var q = normSym(rawQ);
      var items = RG_DATA.items;
      if (!q) {{
        var ilk10Syms = Object.keys(items).filter(function(k) {{
          return items[k].dk === 'ILK10_HAZIR' || items[k].dk === 'ILK10_IZLEME';
        }}).sort(function(a, b) {{ return items[b].p - items[a].p; }});
        var chips = [];
        ilk10Syms.slice(0, 4).forEach(function(s) {{ if (chips.indexOf(s) === -1) chips.push(s); }});
        RG_QUICK.forEach(function(s) {{ if (items[s] && chips.indexOf(s) === -1 && chips.length < 10) chips.push(s); }});
        RG_CUR_LIST = [];
        var chHtml = chips.map(function(s) {{
          var p = items[s] ? items[s].p : 0;
          return '<button type="button" class="hs-chip" data-sym="' + escH(s) + '" onclick="openRontgen(this.dataset.sym)">' + escH(s) + ' <span style="opacity:.65;font-weight:600;">' + p + '</span></button>';
        }}).join('');
        dr.innerHTML = '<div class="hs-drop-hdr">⚡ Hızlı Röntgen (' + RG_DATA.count + ' BIST Hissesi)</div><div class="hs-chips">' + chHtml + '</div>';
        dr.classList.add('open');
        return;
      }}

      var pref = [];
      var mid = [];
      Object.keys(items).forEach(function(sym) {{
        var it = items[sym];
        if (sym.indexOf(q) === 0) pref.push(it);
        else if (sym.indexOf(q) !== -1 || (it.sec && normSym(it.sec).indexOf(q) !== -1)) mid.push(it);
      }});
      pref.sort(function(a, b) {{ return (a.s === q ? -1 : b.s === q ? 1 : b.p - a.p); }});
      mid.sort(function(a, b) {{ return b.p - a.p; }});
      var list = pref.concat(mid).slice(0, 8);
      RG_CUR_LIST = list;
      RG_SEL_IDX = list.length ? 0 : -1;

      if (!list.length) {{
        dr.innerHTML = '<div class="hs-drop-hdr">🔍 "' + escH(q) + '" için BIST hissesi bulunamadı</div>';
        dr.classList.add('open');
        return;
      }}
      var rows = list.map(function(it, idx) {{
        var skClr = it.p >= 75 ? '#a3e635' : (it.p >= 65 ? '#22d3ee' : (it.p >= 50 ? '#fbbf24' : '#fb7185'));
        var gpTxt = it.gp != null ? ((it.gp >= 0 ? '+' : '') + Number(it.gp).toFixed(2) + '%') : '';
        var gpCls = it.gp > 0 ? 'dist-pos' : (it.gp < 0 ? 'dist-neg' : 'dist-flat');
        return '<div class="hs-item' + (idx === 0 ? ' active' : '') + '" data-sym="' + escH(it.s) + '" onclick="openRontgen(this.dataset.sym)">'
          + '<div><span class="hs-item-sym">' + escH(it.s) + '</span> <span class="hs-item-sec">' + escH(it.sec) + '</span></div>'
          + '<div class="hs-item-r"><b style="color:' + skClr + ';">' + it.p + '/100</b> · ' + (it.f != null ? Number(it.f).toFixed(2) + ' ₺' : '—') + ' <span class="' + gpCls + '">' + gpTxt + '</span></div>'
          + '</div>';
      }}).join('');
      dr.innerHTML = '<div class="hs-drop-hdr">FATHERPRO PRO v5 · Enter ile aç</div>' + rows;
      dr.classList.add('open');
    }}

    function closeRontgen() {{
      var ov = document.getElementById('rg-overlay');
      if (ov) ov.classList.remove('open');
    }}

    function _rgLadderHtml(it, isIndex) {{
      if (!it || it.f == null || Number(it.f) <= 0) return '';
      var f = Number(it.f);
      var sr = it.sr || {{}};
      var raw = [];
      var fixed = [];
      function fmtP(v) {{
        return isIndex ? Math.round(Number(v)).toLocaleString('tr-TR') : (Number(v).toFixed(2) + ' ₺');
      }}
      function fmtR(a, b) {{
        return isIndex
          ? (Math.round(Number(a)).toLocaleString('tr-TR') + '–' + Math.round(Number(b)).toLocaleString('tr-TR'))
          : (Number(a).toFixed(2) + '–' + Number(b).toFixed(2) + ' ₺');
      }}

      if (sr.r2 && sr.r2.f != null) raw.push({{ k: 'r2', ic: '🔴', nm: 'R2 Direnç', sn: 'R2', p: Number(sr.r2.f), clr: '#f43f5e', tag: sr.r2.k || '' }});
      if (sr.r1 && sr.r1.f != null) raw.push({{ k: 'r1', ic: '🔴', nm: 'R1 Direnç', sn: 'R1', p: Number(sr.r1.f), clr: '#fb7185', tag: sr.r1.k || '' }});
      if (it.e200v != null && Number(it.e200v) > 0) {{
        var e2v = Number(it.e200v);
        var e2ap = Math.abs((e2v - f) / f * 100);
        var e2Tag = (e2v > f ? 'Direnç' : 'Destek') + (e2ap > 20 ? ' · Uzak' : '');
        raw.push({{ k: 'e200', ic: '🏛️', nm: '1G EMA200', sn: 'EMA200', p: e2v, clr: '#c084fc', tag: e2Tag }});
      }}
      if (it.we34v != null && Number(it.we34v) > 0) {{
        var wev = Number(it.we34v);
        var weap = Math.abs((wev - f) / f * 100);
        var weTag = (wev > f ? 'Direnç' : 'Destek') + (weap > 20 ? ' · Uzak' : '');
        raw.push({{ k: 'we34', ic: '📅', nm: 'Haftalık EMA34', sn: '1H EMA34', p: wev, clr: '#60a5fa', tag: weTag }});
      }}
      if (it.wt3v != null && Number(it.wt3v) > 0) {{
        var wv = Number(it.wt3v);
        var wTag = (it.w && it.w.indexOf('AL') >= 0) ? '1H AL' : ((it.w && it.w.indexOf('DÖNÜŞ') >= 0) ? 'Dönüş' : '1H SAT');
        raw.push({{ k: 'wt3', ic: '🗓️', nm: 'Haftalık T3', sn: '1H T3', p: wv, clr: '#38bdf8', tag: wTag }});
      }}
      if (it.e34v != null && Number(it.e34v) > 0) raw.push({{ k: 'e34', ic: '📊', nm: '1G EMA34', sn: 'EMA34', p: Number(it.e34v), clr: '#fbbf24', tag: '' }});
      if (it.mp != null && Number(it.mp) > 0) {{
        var mpV = Number(it.mp);
        var mpTag = mpV > f ? 'Direnç' : (mpV < f ? 'Destek' : 'Denge');
        var mpClr = mpV > f ? '#fb923c' : (mpV < f ? '#2dd4bf' : '#fbbf24');
        raw.push({{ k: 'mp', ic: '🧭', nm: 'Majör Pusula', sn: 'Pusula', p: mpV, clr: mpClr, tag: mpTag }});
      }}
      if (sr.d1 && sr.d1.f != null) raw.push({{ k: 'd1', ic: '🟢', nm: 'D1 Destek', sn: 'D1', p: Number(sr.d1.f), clr: '#34d399', tag: sr.d1.k || '' }});
      if (sr.d2 && sr.d2.f != null) raw.push({{ k: 'd2', ic: '🟢', nm: 'D2 Destek', sn: 'D2', p: Number(sr.d2.f), clr: '#10b981', tag: sr.d2.k || '' }});

      // Sabit (konfluansla birlestirilmeyen) trade satirlari: Hedef, T1, Guncel Fiyat, Stop, Ideal Alim Bandi
      if (it.hp != null && Number(it.hp) > 0) {{
        var hpV = Number(it.hp);
        fixed.push({{ k: 'tgt', lbl: (it.t1 != null ? '🎯 Ana Hedef' : '🎯 Hedef'), p: hpV, pMin: hpV, pMax: hpV, clr: '#34d399', tag: (it.rr != null ? it.rr + 'R' : ''), conf: false }});
      }}
      if (it.t1 != null && Number(it.t1) > 0) {{
        var t1V = Number(it.t1);
        fixed.push({{ k: 't1', lbl: '🎯 T1 Kâr Al', p: t1V, pMin: t1V, pMax: t1V, clr: '#6ee7b7', tag: 'İlk Hedef', conf: false }});
      }}
      fixed.push({{ k: 'now', lbl: (isIndex ? '⚡ BIST 100 GÜNCEL' : '⚡ GÜNCEL FİYAT'), p: f, pMin: f, pMax: f, clr: '#22d3ee', tag: '', conf: false }});
      if (it.sp != null && Number(it.sp) > 0) {{
        var spV = Number(it.sp);
        fixed.push({{ k: 'sp', lbl: '🛡️ Stop', p: spV, pMin: spV, pMax: spV, clr: '#f87171', tag: '', conf: false }});
      }}
      var isDowntrend = (it.e34p != null && Number(it.e34p) < -0.5) || (it.gd && it.gd.indexOf('EMA34 Altı') >= 0);
      var showBand = !isDowntrend && (it.p == null || Number(it.p) >= 45) && it.aa != null && it.au != null && Number(it.au) >= Number(it.aa) && Number(it.aa) > 0;
      if (showBand) {{
        var aaV = Number(it.aa), auV = Number(it.au);
        var midB = (aaV + auV) / 2;
        fixed.push({{ k: 'band', lbl: '🟩 İdeal Alım', p: midB, pMin: aaV, pMax: auV, clr: '#34d399', tag: 'Emir Bandı', conf: false }});
      }}

      // Konfluans birlestirme: sadece bagimsiz yapisal/gosterge seviyeleri (<= %0.55) tek guclu satirda toplanir
      var ordMap = {{ r2: 1, r1: 2, e200: 3, we34: 4, wt3: 5, mp: 6, e34: 7, d1: 8, d2: 9 }};
      raw.sort(function(a, b) {{
        if (Math.abs(b.p - a.p) > 0.0001) return b.p - a.p;
        return (ordMap[a.k] || 20) - (ordMap[b.k] || 20);
      }});

      var merged = [];
      for (var i = 0; i < raw.length; i++) {{
        var cur = raw[i];
        var last = merged.length ? merged[merged.length - 1] : null;
        if (last && Math.abs(last.pMax - cur.p) / f <= 0.0055) {{
          last.items.push(cur);
          last.pMin = Math.min(last.pMin, cur.p);
          last.pMax = Math.max(last.pMax, cur.p);
          last.p = (last.pMin + last.pMax) / 2;
        }} else {{
          merged.push({{ items: [cur], p: cur.p, pMin: cur.p, pMax: cur.p }});
        }}
      }}

      var lvls = fixed.slice();
      merged.forEach(function(g) {{
        if (g.items.length === 1) {{
          var x = g.items[0];
          lvls.push({{ k: x.k, lbl: x.ic + ' ' + x.nm, p: x.p, pMin: x.p, pMax: x.p, clr: x.clr, tag: x.tag, conf: false }});
        }} else {{
          var names = [];
          var extraTag = '';
          g.items.forEach(function(x) {{
            if (names.indexOf(x.sn) < 0) names.push(x.sn);
            if (!extraTag && x.tag && x.tag.indexOf('x') >= 0) extraTag = x.tag;
          }});
          var mainClr = g.p >= f ? '#fb7185' : '#34d399';
          lvls.push({{
            k: 'conf',
            lbl: '✨ ' + names.join(' + '),
            p: g.p,
            pMin: g.pMin,
            pMax: g.pMax,
            clr: mainClr,
            tag: extraTag ? ('Konfluans · ' + extraTag) : 'Konfluans',
            conf: true
          }});
        }}
      }});

      lvls.sort(function(a, b) {{
        if (Math.abs(b.p - a.p) > 0.0001) return b.p - a.p;
        var o2 = {{ r2: 1, tgt: 2, t1: 3, r1: 4, conf: 5, e200: 6, we34: 7, wt3: 8, mp: 9, e34: 10, now: 11, band: 12, d1: 13, sp: 14, d2: 15 }};
        return (o2[a.k] || 20) - (o2[b.k] || 20);
      }});

      var maxAbsPct = 2;
      lvls.forEach(function(lv) {{
        if (lv.k === 'now') return;
        var ap = Math.abs((lv.p - f) / f * 100);
        if (ap > maxAbsPct) maxAbsPct = ap;
      }});
      var normMax = Math.max(2, Math.min(maxAbsPct, 15));
      var gpTxt = it.gp != null ? ((it.gp >= 0 ? '+' : '') + Number(it.gp).toFixed(2) + '%') : '';
      var gpClr = it.gp > 0 ? '#34d399' : (it.gp < 0 ? '#fb7185' : '#94a3b8');

      // 52H Konum Mini Çubuğu
      var h52Html = '';
      if (it.l52 != null && it.h52 != null && Number(it.h52) > Number(it.l52)) {{
        var l52 = Number(it.l52), h52 = Number(it.h52);
        var p52 = Math.max(0, Math.min(100, Math.round(((f - l52) / (h52 - l52)) * 100)));
        var l52s = isIndex ? Math.round(l52).toLocaleString('tr-TR') : l52.toFixed(2);
        var h52s = isIndex ? Math.round(h52).toLocaleString('tr-TR') : h52.toFixed(2);
        h52Html = '<span class="rg-lad-52">52H: ' + l52s
          + '<span class="rg-lad-52-tr"><span class="rg-lad-52-dot" style="left:' + p52 + '%;"></span></span>'
          + h52s + ' <b style="color:#e2e8f0;">(%' + p52 + ')</b></span>';
      }}

      // Harita ustu akilli tek satir karar uyarisi (endeks disi hisselerde trend, R:R ve sismislik ile %100 tutarli)
      var noteHtml = '';
      if (!isIndex) {{
        var r1Dist = (sr.r1 && sr.r1.f != null) ? ((Number(sr.r1.f) - f) / f * 100) : 99;
        var isSismis = Boolean(it.gd && it.gd.indexOf('Şişmiş') >= 0);
        var isR1Bekle = Boolean(it.vn && it.vn.indexOf('R1 Kırılımı Bekle') >= 0);
        if (r1Dist > 0 && r1Dist <= 2.0 && !isR1Bekle) {{
          noteHtml = '<div class="rg-lad-note warn">⚠️ Kafa üstü R1 direnci (' + Number(sr.r1.f).toFixed(2) + ' ₺ · +' + r1Dist.toFixed(1) + '%) — hacimli kırılım veya D1 desteğine çekilme izlenmeli.</div>';
        }} else if (it.sp != null && sr.d1 && sr.d1.f != null && Number(it.sp) >= Number(sr.d1.f) && ((f - Number(sr.d1.f)) / f * 100) <= 6.5) {{
          noteHtml = '<div class="rg-lad-note warn">⚠️ Stop seviyesi (' + Number(it.sp).toFixed(2) + ' ₺) D1 desteğinin (' + Number(sr.d1.f).toFixed(2) + ' ₺) üstünde — risk yönetimi temkinli tutulmalı.</div>';
        }} else if (it.rr != null && Number(it.rr) < 1.35 && !isR1Bekle) {{
          noteHtml = '<div class="rg-lad-note warn">⚖️ Risk/Ödül oranı dar (' + Number(it.rr).toFixed(1) + 'R) — mevcut fiyattan giriş verimsiz, desteğe çekilme beklenmeli.</div>';
        }} else if (showBand && f > Number(it.au) * 1.015) {{
          var ustPct = (f - Number(it.au)) / Number(it.au) * 100;
          noteHtml = '<div class="rg-lad-note info">⏳ Fiyat ideal alım bandının +' + ustPct.toFixed(1) + '% üzerinde — emir pususu bölgesi: ' + Number(it.aa).toFixed(2) + '–' + Number(it.au).toFixed(2) + ' ₺.</div>';
        }} else if (showBand && !isSismis && (it.p == null || Number(it.p) >= 55) && f >= Number(it.aa) * 0.995 && f <= Number(it.au) * 1.005) {{
          noteHtml = '<div class="rg-lad-note ok">✅ Fiyat ideal alım bandında (' + Number(it.aa).toFixed(2) + '–' + Number(it.au).toFixed(2) + ' ₺) — stop ATR/destek disipliniyle konumlandı.</div>';
        }}
      }}

      var rows = lvls.map(function(lv) {{
        if (lv.k === 'now') {{
          return '<div class="rg-lad-row now">'
            + '<div class="rg-lad-name" style="color:#67e8f9;">' + lv.lbl + '</div>'
            + '<div style="height:2px;background:linear-gradient(90deg,rgba(34,211,238,.55),rgba(16,185,129,.25));border-radius:99px;"></div>'
            + '<div class="rg-lad-val" style="color:#ffffff;">' + fmtP(f) + (gpTxt ? '<span class="rg-lad-pct" style="color:' + gpClr + ';">' + gpTxt + '</span>' : '') + '</div>'
            + '</div>';
        }}
        var pct = (lv.p - f) / f * 100;
        var w = Math.max(7, Math.min(100, Math.sqrt(Math.min(Math.abs(pct), normMax) / normMax) * 100));
        var pTxt = (pct >= 0 ? '+' : '') + pct.toFixed(1) + '%';
        var pClr = pct >= 0 ? '#34d399' : '#fb7185';
        if (lv.k === 'r1' || lv.k === 'r2') pClr = '#fb7185';
        else if (lv.k === 'e34') pClr = '#fbbf24';
        else if (lv.k === 'e200' || lv.k === 'we34' || lv.k === 'wt3' || lv.k === 'mp') pClr = lv.clr;
        else if (lv.k === 'd1' || lv.k === 'd2' || lv.k === 'band') pClr = '#34d399';
        var rowCls = 'rg-lad-row ' + (lv.p >= f ? 'above' : 'below') + (lv.conf ? ' conf' : '') + (lv.k === 'band' ? ' band' : '');
        var tagH = lv.tag ? ' <span class="rg-lad-tag">' + escH(lv.tag) + '</span>' : '';
        var valTxt = (lv.k === 'band' || (lv.conf && (lv.pMax - lv.pMin) >= (isIndex ? 5 : 0.02)))
          ? fmtR(lv.pMin, lv.pMax)
          : fmtP(lv.p);
        return '<div class="' + rowCls + '">'
          + '<div class="rg-lad-name" style="color:' + lv.clr + ';">' + lv.lbl + tagH + '</div>'
          + '<div class="rg-lad-bar"><div class="rg-lad-fill" style="width:' + w.toFixed(0) + '%;background:' + lv.clr + ';"></div></div>'
          + '<div class="rg-lad-val" style="color:#e2e8f0;">' + valTxt + '<span class="rg-lad-pct" style="color:' + pClr + ';">' + pTxt + '</span></div>'
          + '</div>';
      }}).join('');

      var ladTitle = isIndex ? '🧭 BIST 100 SEVİYE HARİTASI (ENDEKSE GÖRE % MESAFE)' : '🧭 FİYAT SEVİYE HARİTASI (GÜNCEL FİYATA GÖRE % MESAFE)';
      return '<div class="rg-lad-box">'
        + '<div class="rg-lad-hdr"><span>' + ladTitle + '</span>' + h52Html + '</div>'
        + noteHtml
        + '<div class="rg-lad-list">' + rows + '</div>'
        + '</div>';
    }}

    function _rgRsiMeter(lbl, val) {{
      if (val == null) return '';
      var v = Math.max(0, Math.min(100, Number(val)));
      var zTxt = v > 70 ? 'Aşırı Alım' : (v >= 50 ? 'Güçlü' : (v < 32 ? 'Aşırı Satım' : 'Zayıf'));
      return '<div class="rg-rsi-wrap">'
        + '<div class="rg-rsi-top"><span>' + lbl + ': <b style="color:#f8fafc;">' + v.toFixed(1) + '</b></span><span>' + zTxt + '</span></div>'
        + '<div class="rg-rsi-track"><div class="rg-rsi-dot" style="left:' + v.toFixed(1) + '%;"></div></div>'
        + '</div>';
    }}

    function _rgVadeCard(cls, ttl, score, sigs, rsiLbl, rsiVal, bullets, fallbackTxt) {{
      var sc = score != null ? Number(score) : 50;
      var clr = sc >= 70 ? '#10b981' : (sc >= 45 ? '#f59e0b' : '#f43f5e');
      var durum = sc >= 70 ? 'Güçlü' : (sc >= 45 ? 'Dönüş / Dengeli' : 'Baskılı');
      var sigHtml = sigs.map(function(sg) {{
        var sCls = sg.st === 2 ? 'ok' : (sg.st === 1 ? 'mid' : 'no');
        var ic = sg.st === 2 ? '✓' : (sg.st === 1 ? '~' : '✗');
        return '<span class="rg-sig ' + sCls + '">' + escH(sg.t) + ' ' + ic + '</span>';
      }}).join('');
      var bulHtml = '';
      if (bullets && bullets.length) {{
        bulHtml = '<ul class="rg-bullets">' + bullets.map(function(b) {{ return '<li>' + escH(b) + '</li>'; }}).join('') + '</ul>';
      }} else {{
        bulHtml = '<div style="font-size:12.8px;line-height:1.58;">' + escH(fallbackTxt || '') + '</div>';
      }}
      return '<div class="rg-vade-card ' + cls + '">'
        + '<div class="rg-vade-hdr"><span class="rg-vade-ttl">' + ttl + '</span><span class="rg-vade-badge" style="color:' + clr + ';border-color:' + clr + '55;background:' + clr + '18;">' + durum + ' · ' + sc + '/100</span></div>'
        + '<div class="rg-vbar"><div class="rg-vbar-fill" style="width:' + sc + '%;background:' + clr + ';"></div></div>'
        + '<div class="rg-sig-row">' + sigHtml + '</div>'
        + _rgRsiMeter(rsiLbl, rsiVal)
        + bulHtml
        + '</div>';
    }}

    function _rgPillarsHtml(it, rs1Txt, rs4Txt) {{
      var v = it.viz;
      if (!v || !v.sc || v.sc.length < 3) {{
        return '<div class="sub" style="margin:6px 0 2px;color:#94a3b8;">📊 ' + escH(it.sk) + ' · <span style="color:#71717a;">RS 1A:' + rs1Txt + ' / 10G:' + rs4Txt + '</span></div>';
      }}
      var st = v.sc[0], sg = v.sc[1], sp = v.sc[2], dv = v.sc[3] || 0, cz = v.sc[4] || 0;
      function pBar(nm, val, mx, clr) {{
        var w = Math.max(0, Math.min(100, (val / mx) * 100));
        return '<div class="rg-pil"><div class="rg-pil-top"><span>' + nm + '</span><b>' + val + '/' + mx + '</b></div>'
          + '<div class="rg-pil-bar"><div class="rg-pil-fill" style="width:' + w.toFixed(0) + '%;background:' + clr + ';"></div></div></div>';
      }}
      var ek = [];
      if (dv > 0) ek.push('<span style="color:#34d399;">Uyum +' + dv + '</span>');
      if (cz < 0) ek.push('<span style="color:#fb7185;">Ceza ' + cz + '</span>');
      if (it.atr != null) ek.push('ATR %' + Number(it.atr).toFixed(1));
      if (it.adx) ek.push('ADX ' + escH(it.adx));
      if (it.hx != null) {{
        var akT = it.ak ? ' · Aküm✓' : '';
        var mdT = it.mc20 != null ? (' · 20G Med ' + Number(it.mc20).toFixed(0) + 'M') : '';
        ek.push('Hacim ' + Number(it.hx).toFixed(1) + 'x (' + (it.hm != null ? Number(it.hm).toFixed(1) : '0') + 'M ₺' + akT + mdT + ')');
      }}
      ek.push('RS 1A: ' + rs1Txt + ' / 10G: ' + rs4Txt);
      return '<div class="rg-pillars">'
        + pBar('🧭 Trend &amp; Yapı', st, 30, '#22d3ee')
        + pBar('🎯 Giriş &amp; R:R', sg, 35, '#10b981')
        + pBar('💰 Para &amp; RS', sp, 35, '#a855f7')
        + '</div>'
        + '<div class="sub" style="margin:0 0 6px;color:#94a3b8;">' + ek.join(' · ') + '</div>';
    }}

    function openRontgen(sym) {{
      closeSearchDrop();
      var ov = document.getElementById('rg-overlay');
      var md = document.getElementById('rg-modal');
      if (!ov || !md) return;
      if (!RG_DATA || !RG_DATA.items) {{
        md.innerHTML = '<div style="padding:30px;text-align:center;color:#94a3b8;">⏳ Analiz verisi yükleniyor...</div>';
        ov.classList.add('open');
        ensureAnalizData().then(function(d) {{
          if (!d || !d.items) {{
            md.innerHTML = '<div style="padding:24px;text-align:center;color:#fb7185;">⚠️ Analiz verisi yüklenemedi.<div style="margin-top:12px;"><button type="button" class="rg-close" onclick="closeRontgen()" title="Kapat">✕</button></div></div>';
            return;
          }}
          openRontgen(sym);
        }});
        return;
      }}
      var it = RG_DATA.items[normSym(sym)];
      if (!it) {{
        md.innerHTML = '<div style="padding:24px;text-align:center;color:#fb7185;">⚠️ ' + escH(sym) + ' için analiz verisi bulunamadı.</div>';
        ov.classList.add('open');
        return;
      }}

      var skClr = it.p >= 80 ? '#a3e635' : (it.p >= 70 ? '#22d3ee' : (it.p >= 55 ? '#fbbf24' : '#fb7185'));
      var gpTxt = it.gp != null ? (' (Gün: ' + (it.gp >= 0 ? '+' : '') + Number(it.gp).toFixed(2) + '%)') : '';
      var gpCls = it.gp > 0 ? 'dist-pos' : (it.gp < 0 ? 'dist-neg' : 'dist-flat');

      var dBadge = '<span class="badge b-dip">📊 TARAMA DIŞI</span>';
      var ozCls = 'oz-info';
      if (it.dk === 'ILK10_HAZIR') {{ dBadge = '<span class="badge b-pb">🟢 İLK10 · ALIM HAZIR</span>'; ozCls = 'oz-ok'; }}
      else if (it.dk === 'ILK10_IZLEME') {{ dBadge = '<span class="badge b-gold">🟡 İLK10 · İZLEME</span>'; ozCls = 'oz-warn'; }}
      else if (it.dk === 'VETOLU' || it.dk === 'GLOBAL_DISI') {{ dBadge = '<span class="badge b-sqz">🛡️ VETOLU / FİLTRE DIŞI</span>'; ozCls = 'oz-bad'; }}
      else if (it.dk === 'TARAMADA') {{ dBadge = '<span class="badge b-ema">⚡ TARAMADA</span>'; ozCls = 'oz-warn'; }}
      else if (it.p >= 70 && it.e34p >= 0 && it.rr >= 1.8) {{ ozCls = 'oz-ok'; }}
      else if (it.e34p != null && Number(it.e34p) < -0.5) {{ ozCls = 'oz-bad'; }}

      var ozTxt = it.oz || ((it.art && it.art.length) ? it.art.join(' · ') : '');
      var ogArr = Array.isArray(it.og) ? it.og : [];
      var orArr = Array.isArray(it.orisk) ? it.orisk.slice() : [];
      if (it.vn && it.dk === 'GLOBAL_DISI' && orArr.indexOf(it.vn) === -1) orArr.unshift(it.vn);
      else if (!orArr.length && it.vn && it.dk !== 'TARAMA_DISI') orArr.push(it.vn);
      if (!orArr.length && it.uy && it.uy.length) orArr = it.uy.slice();
      var ogHtml = ogArr.length
        ? '<div class="oz-chips">' + ogArr.map(function(g) {{ return '<span class="oz-chip">✓ ' + escH(g) + '</span>'; }}).join('') + '</div>'
        : '';
      var orHtml = orArr.length
        ? '<div class="oz-risk">⚠️ <b>Şart / Risk:</b> ' + escH(orArr.join(' · ')) + '</div>'
        : '';
      var ozCardHtml = (ozTxt || ogHtml || orHtml)
        ? '<div class="oz-card ' + ozCls + '">'
          + '<div class="oz-ttl">💡 YATIRIMCI KARAR ÖZETİ</div>'
          + (ozTxt ? '<div class="oz-main">' + escH(ozTxt) + '</div>' : '')
          + ogHtml + orHtml
          + '</div>'
        : '';

      var trHtml = (it.tr && it.tr.length)
        ? '<div class="sub" style="margin-bottom:8px;color:#cbd5e1;"><b>Aktif Taramalar:</b> ' + escH(it.tr.join(' · ')) + '</div>'
        : '';

      var rs1Txt = it.rs1 != null ? ((it.rs1 >= 0 ? '+' : '') + Number(it.rs1).toFixed(1) + '%') : '—';
      var rs4Txt = it.rs4 != null ? ((it.rs4 >= 0 ? '+' : '') + Number(it.rs4).toFixed(1) + '%') : '—';

      var viz = it.viz || {{}};
      var kArr = viz.k || [0, 0, 0, 0];
      var oArr = viz.o || [0, 0, 0, 0];
      var tfShort = it.fb1g ? '1G yedek' : '4S';
      var kvSigs = [
        {{ t: tfShort + ' ST', st: kArr[0] ? 2 : 0 }},
        {{ t: tfShort + ' T3', st: kArr[1] ? 2 : 0 }},
        {{ t: tfShort + ' E34', st: kArr[2] ? 2 : 0 }},
        {{ t: 'MACD', st: kArr[3] ? 2 : 0 }}
      ];
      var ovSigs = [
        {{ t: '1H T3', st: oArr[0] }},
        {{ t: 'EMA200', st: oArr[1] ? 2 : 0 }},
        {{ t: '1G E34', st: oArr[2] ? 2 : 0 }},
        {{ t: '1G ST', st: oArr[3] ? 2 : 0 }}
      ];
      var kvFallback = it.kv || ((viz.kb && viz.kb.length) ? viz.kb.join(' ') : '');
      var ovFallback = it.ov || ((viz.ob && viz.ob.length) ? viz.ob.join(' ') : '');
      var chartHtml = _rgLadderHtml(it);
      var kvCardHtml = _rgVadeCard('kv', it.fb1g ? '⏱️ KISA VADE (1G YEDEK)' : '⏱️ KISA VADE (4 SAATLİK)', viz.ks, kvSigs, tfShort + ' RSI', it.rsi, viz.kb, kvFallback);
      var ovCardHtml = _rgVadeCard('ov', '🗓️ ORTA VADE (GÜNLÜK &amp; HAFTALIK)', viz.os, ovSigs, '1G RSI', it.drsi, viz.ob, ovFallback);
      var pillarsHtml = _rgPillarsHtml(it, rs1Txt, rs4Txt);

      md.innerHTML = ''
        + '<div class="rg-hdr">'
        + '  <div>'
        + '    <div style="display:flex;align-items:center;flex-wrap:wrap;gap:8px;">'
        + '      <span class="rg-sym">' + escH(it.s) + '</span>'
        + '      ' + dBadge
        + '      <span class="badge b-gold">' + escH(it.d) + '</span>'
        + '      <a class="rg-tv-btn" href="https://tr.tradingview.com/chart/?symbol=BIST:' + escH(it.s) + '&interval=D" target="_blank" rel="noopener noreferrer">📈 1G Grafik ↗</a>'
        + '      <a class="rg-tv-btn" href="https://tr.tradingview.com/chart/?symbol=BIST:' + escH(it.s) + '&interval=240" target="_blank" rel="noopener noreferrer">⏱️ 4S Grafik ↗</a>'
        + '      <button type="button" class="wl-star-btn" data-wl-sym="' + escH(it.s) + '" onclick="toggleWatch(this.dataset.wlSym)">☆ Takibe Al</button>'
        + '    </div>'
        + '    <div style="margin-top:6px;display:flex;align-items:center;flex-wrap:wrap;gap:10px;font-size:13px;">'
        + '      <span class="mono" style="font-size:16px;font-weight:800;color:#fff;">' + (it.f != null ? Number(it.f).toFixed(2) + ' ₺' : '—') + '</span>'
        + '      <span class="mono ' + gpCls + '" style="font-size:12.5px;">' + gpTxt + '</span>'
        + (it.sec ? '      <span class="sec-tag">' + escH(it.sec) + '</span>' : '')
        + '    </div>'
        + '  </div>'
        + '  <div style="display:flex;align-items:center;gap:10px;">'
        + '    <div class="t5-score" style="border-color:' + skClr + ';color:' + skClr + ';">' + it.p + '<span>/100</span></div>'
        + '    <button type="button" class="rg-close" onclick="closeRontgen()" title="Kapat (ESC)">✕</button>'
        + '  </div>'
        + '</div>'
        + trHtml + ozCardHtml
        + chartHtml
        + '<div class="rg-vade-grid">' + kvCardHtml + ovCardHtml + '</div>'
        + pillarsHtml
        + '<div class="rg-foot"><span>🕒 Veri: ' + escH(RG_DATA.updated_at) + ' · BIST100: ' + escH(RG_DATA.bist100_rejim) + ' (' + RG_DATA.bist100_skor + '/100)</span><span>ESC ile kapat · Yeni hisse için Ctrl+K</span></div>';

      ov.classList.add('open');
      syncWatchUI();
      var inp = document.getElementById('hs-inp');
      if (inp) inp.blur();
    }}

    (function() {{
      var inp = document.getElementById('hs-inp');
      var wrap = document.getElementById('hs-wrap');
      if (!inp || !wrap) return;
      inp.addEventListener('focus', function() {{
        ensureAnalizData();
        renderSearchDrop(inp.value);
      }});
      inp.addEventListener('input', function() {{
        renderSearchDrop(inp.value);
      }});
      inp.addEventListener('keydown', function(e) {{
        var dr = document.getElementById('hs-drop');
        if (e.key === 'Escape') {{ closeSearchDrop(); inp.blur(); return; }}
        if (!dr || !dr.classList.contains('open')) return;
        if (e.key === 'ArrowDown' && RG_CUR_LIST.length) {{
          e.preventDefault();
          RG_SEL_IDX = (RG_SEL_IDX + 1) % RG_CUR_LIST.length;
          dr.querySelectorAll('.hs-item').forEach(function(el, i) {{ el.classList.toggle('active', i === RG_SEL_IDX); }});
        }} else if (e.key === 'ArrowUp' && RG_CUR_LIST.length) {{
          e.preventDefault();
          RG_SEL_IDX = (RG_SEL_IDX - 1 + RG_CUR_LIST.length) % RG_CUR_LIST.length;
          dr.querySelectorAll('.hs-item').forEach(function(el, i) {{ el.classList.toggle('active', i === RG_SEL_IDX); }});
        }} else if (e.key === 'Enter') {{
          e.preventDefault();
          if (RG_SEL_IDX >= 0 && RG_CUR_LIST[RG_SEL_IDX]) {{
            openRontgen(RG_CUR_LIST[RG_SEL_IDX].s);
          }} else if (inp.value.trim()) {{
            openRontgen(normSym(inp.value));
          }}
        }}
      }});
      document.addEventListener('click', function(e) {{
        if (!wrap.contains(e.target)) closeSearchDrop();
      }});
      document.addEventListener('keydown', function(e) {{
        if ((e.ctrlKey || e.metaKey) && e.key.toLowerCase() === 'k') {{
          e.preventDefault();
          closeRontgen();
          closeWatchlist(true);
          inp.focus();
          inp.select();
        }} else if (e.key === 'Escape') {{
          closeRontgen();
          closeWatchlist();
          closeSearchDrop();
        }}
      }});
    }})();

    function fAna(mode, btn) {{
      document.querySelectorAll('#aflt .fbtn').forEach(b => b.classList.remove('active'));
      btn.classList.add('active');
      document.querySelectorAll('#atbl tbody tr').forEach(tr => {{
        var ok = true;
        if (mode === 'combo') ok = tr.dataset.combo === '1';
        else if (mode === 'dip') ok = tr.dataset.dip === '1';
        else if (mode === 'ema') ok = tr.dataset.ema === '1';
        else if (mode === 'new') ok = tr.dataset.new === '1';
        tr.style.display = ok ? '' : 'none';
      }});
    }}
    function fEk(mode, btn) {{
      document.querySelectorAll('#eflt .fbtn').forEach(b => b.classList.remove('active'));
      btn.classList.add('active');
      document.querySelectorAll('#etbl tbody tr').forEach(tr => {{
        var ok = true;
        if (mode === 'pb') ok = tr.dataset.pb === '1';
        else if (mode === 'sqz') ok = tr.dataset.sqz === '1';
        else if (mode === 'rs') ok = tr.dataset.rs === '1';
        else if (mode === 'div') ok = tr.dataset.div === '1';
        else if (mode === 'vcp') ok = tr.dataset.vcp === '1';
        else if (mode === 'uclu') ok = tr.dataset.uclu === '1';
        else if (mode === 'dipboom') ok = tr.dataset.dipboom === '1';
        else if (mode === 'multi') ok = tr.dataset.multi === '1';
        tr.style.display = ok ? '' : 'none';
      }});
    }}
    function fMalibaba(mode, btn) {{
      document.querySelectorAll('#mflt .fbtn').forEach(b => b.classList.remove('active'));
      btn.classList.add('active');
      document.querySelectorAll('#mtbl tbody tr').forEach(tr => {{
        var ok = true;
        if (mode === 'aplus') ok = tr.dataset.aplus === '1';
        else if (mode === 'onay') ok = tr.dataset.onay === '1';
        else if (mode === 'yeni') ok = tr.dataset.yeni === '1';
        else if (mode === 'taze') ok = tr.dataset.taze === '1';
        else if (mode === 'cizgi') ok = tr.dataset.cizgi === '1';
        else if (mode === 'macd') ok = tr.dataset.macd === '1';
        else if (mode === 'rs') ok = tr.dataset.rs === '1';
        else if (mode === 'e200') ok = tr.dataset.e200 === '1';
        tr.style.display = ok ? '' : 'none';
      }});
    }}
    function fVeto(kat, btn) {{
      document.querySelectorAll('#vflt .fbtn').forEach(function(b) {{ b.classList.remove('active'); }});
      if (btn) btn.classList.add('active');
      document.querySelectorAll('#vtbl tbody tr').forEach(function(tr) {{
        tr.style.display = (kat === 'all' || tr.dataset.kat === kat) ? '' : 'none';
      }});
    }}
    function hydrateIlk10Ladder(sym) {{
      var slot = document.getElementById('i10-lad-' + sym);
      if (!slot || slot.dataset.loaded === '1') return;
      ensureAnalizData().then(function(d) {{
        if (!d || !d.items || !d.items[sym]) return;
        var h = _rgLadderHtml(d.items[sym]);
        if (h) {{
          slot.innerHTML = h;
          slot.dataset.loaded = '1';
        }}
      }});
    }}
    function toggleIlk10(ev, sym) {{
      if (ev && ev.target && ev.target.closest && ev.target.closest('a,button')) return;
      var det = document.getElementById('det-' + sym);
      var btn = document.getElementById('btn-' + sym);
      if (!det) return;
      var open = det.style.display === 'none' || det.style.display === '';
      det.style.display = open ? 'table-row' : 'none';
      if (btn) btn.textContent = open ? '▴ Kapat' : '▾ Detay';
      if (open) {{
        var tw = det.closest('.twrap');
        if (tw) tw.scrollLeft = 0;
        hydrateIlk10Ladder(sym);
      }}
    }}
    function toggleAllIlk10(btnEl) {{
      var dets = document.querySelectorAll('#i10tbl .acc-det');
      var anyClosed = false;
      dets.forEach(d => {{ if (d.style.display === 'none' || d.style.display === '') anyClosed = true; }});
      dets.forEach(d => {{
        d.style.display = anyClosed ? 'table-row' : 'none';
        var sym = d.id.replace('det-', '');
        var b = document.getElementById('btn-' + sym);
        if (b) b.textContent = anyClosed ? '▴ Kapat' : '▾ Detay';
        if (anyClosed) hydrateIlk10Ladder(sym);
      }});
      if (btnEl) btnEl.textContent = anyClosed ? '▴ Tümünü Kapat' : '▾ Tümünü Aç';
    }}
    function getWatchlist() {{
      try {{
        var arr = JSON.parse(localStorage.getItem('fp_watch') || '[]');
        if (!Array.isArray(arr)) return [];
        return arr.map(normSym).filter(Boolean);
      }} catch (e) {{
        return [];
      }}
    }}
    function saveWatchlist(arr) {{
      try {{ localStorage.setItem('fp_watch', JSON.stringify(arr)); }} catch (e) {{}}
    }}
    function syncWatchUI() {{
      var wl = getWatchlist();
      var cnt = document.getElementById('wl-cnt');
      if (cnt) cnt.textContent = String(wl.length);
      document.querySelectorAll('.wl-star-btn[data-wl-sym]').forEach(function(btn) {{
        var s = normSym(btn.dataset.wlSym);
        var saved = wl.indexOf(s) !== -1;
        btn.classList.toggle('saved', saved);
        if (btn.classList.contains('wl-mini')) {{
          btn.textContent = saved ? '★' : '☆';
          btn.title = s + (saved ? ' Takipten Çıkar' : ' Takibe Al');
        }} else {{
          btn.textContent = saved ? '★ Takibimde' : '☆ Takibe Al';
        }}
      }});
    }}
    function toggleWatch(sym) {{
      var s = normSym(sym);
      if (!s) return;
      var wl = getWatchlist();
      var idx = wl.indexOf(s);
      if (idx === -1) wl.push(s);
      else wl.splice(idx, 1);
      saveWatchlist(wl);
      syncWatchUI();
      var wov = document.getElementById('wl-overlay');
      if (wov && wov.classList.contains('open')) renderWatchlistBody();
    }}
    function switchPusu(tab, btn) {{
      var pb = document.getElementById('pusu-pane-pb');
      var r1 = document.getElementById('pusu-pane-r1');
      if (pb) pb.style.display = (tab === 'pb') ? 'block' : 'none';
      if (r1) r1.style.display = (tab === 'r1') ? 'block' : 'none';
      if (btn && btn.parentElement) {{
        btn.parentElement.querySelectorAll('.fbtn').forEach(function(b) {{ b.classList.remove('active'); }});
        btn.classList.add('active');
      }}
    }}
    function exportWatchlist(btn) {{
      var wl = getWatchlist();
      if (!wl.length) return;
      var txt = wl.join(',');
      if (navigator.clipboard && navigator.clipboard.writeText) {{
        navigator.clipboard.writeText(txt).then(function() {{
          if (btn) {{ var old = btn.textContent; btn.textContent = '✓ Kopyalandı'; setTimeout(function() {{ btn.textContent = old; }}, 1600); }}
        }}).catch(function() {{ window.prompt('Takip listen (kopyala):', txt); }});
      }} else {{
        window.prompt('Takip listen (kopyala):', txt);
      }}
    }}
    function importWatchlist() {{
      var raw = window.prompt('Aktarılacak hisse kodlarını virgül veya boşlukla yapıştır (örn. THYAO,ISGYO,AYGAZ):', '');
      if (!raw) return;
      var tokens = raw.replace(/[^A-Za-z0-9İıŞşĞğÜüÖöÇç]+/g, ' ').trim().split(' ').map(normSym).filter(function(s) {{ return s.length >= 2 && s.length <= 8 && /^[A-Z0-9]+$/.test(s); }});
      if (!tokens.length) return;
      var wl = getWatchlist();
      tokens.forEach(function(s) {{ if (wl.indexOf(s) === -1) wl.push(s); }});
      saveWatchlist(wl);
      syncWatchUI();
      renderWatchlistBody();
    }}
    function clearWatchlist() {{
      saveWatchlist([]);
      syncWatchUI();
      renderWatchlistBody();
    }}
    function closeWatchlist(skipReload) {{
      var wov = document.getElementById('wl-overlay');
      if (wov) wov.classList.remove('open');
      if (!skipReload && HAS_NEW_DATA && !isUserBusy()) {{
        setTimeout(function() {{ if (!isUserBusy()) reloadFresh(); }}, 350);
      }}
    }}
    function renderWatchlistBody() {{
      var md = document.getElementById('wl-modal');
      if (!md) return;
      var wl = getWatchlist();
      var expBtn = wl.length ? '<button type="button" class="wl-io-btn" onclick="exportWatchlist(this)">📤 Kopyala</button>' : '';
      var impBtn = '<button type="button" class="wl-io-btn" onclick="importWatchlist()">📥 İçe Aktar</button>';
      var clrBtn = wl.length ? '<button type="button" class="wl-clear-btn" onclick="clearWatchlist()">Temizle</button>' : '';
      var hdr = '<div class="rg-hdr" style="margin-bottom:8px;padding-bottom:10px;">'
        + '<div><div class="rg-sym" style="font-size:19px;">⭐ Takip Listem (' + wl.length + ')</div>'
        + '<div class="sub">Tarayıcıda saklanır · 📤/📥 ile telefon↔PC arası tek tıkla taşıyabilirsin</div></div>'
        + '<div style="display:flex;align-items:center;flex-wrap:wrap;gap:6px;">' + expBtn + impBtn + clrBtn
        + '<button type="button" class="rg-close" onclick="closeWatchlist()" title="Kapat (ESC)">✕</button></div></div>';
      if (!wl.length) {{
        md.innerHTML = hdr + '<div class="empty">Henüz takip listen boş. Röntgen modalında, İLK10 detayında veya Emir Pususu kartlarında <b>☆ Takibe Al</b> butonuna tıklayarak hisse ekleyebilir, ya da <b>📥 İçe Aktar</b> ile başka cihazdan yapıştırabilirsin.</div>';
        return;
      }}
      if (!RG_DATA || !RG_DATA.items) {{
        md.innerHTML = hdr + '<div style="padding:24px;text-align:center;color:#94a3b8;">⏳ Analiz verisi yükleniyor...</div>';
        ensureAnalizData().then(function(d) {{
          if (!d || !d.items) {{
            md.innerHTML = hdr + '<div class="empty" style="color:#fb7185;">⚠️ Analiz verisi yüklenemedi.</div>';
            return;
          }}
          renderWatchlistBody();
        }});
        return;
      }}
      var list = wl.map(function(s) {{ return RG_DATA.items[s] || {{ s: s, p: -1, missing: true }}; }});
      list.sort(function(a, b) {{ return (b.p || 0) - (a.p || 0); }});
      var wlSepetHtml = '';
      if (list.length >= 3) {{
        var secCnt = {{}};
        list.forEach(function(it) {{ if (it.sec) secCnt[it.sec] = (secCnt[it.sec] || 0) + 1; }});
        var topS = '', topN = 0;
        Object.keys(secCnt).forEach(function(k) {{ if (secCnt[k] > topN) {{ topN = secCnt[k]; topS = k; }} }});
        var sPct = Math.round((topN / list.length) * 100);
        if (sPct >= 50) {{
          var trEk = function(n) {{
            n = Math.abs(Math.round(n));
            if (n === 100) return 'ü';
            var o = {{ 0:'ı', 10:'u', 20:'si', 30:'u', 40:'ı', 50:'si', 60:'ı', 70:'i', 80:'i', 90:'ı' }};
            var b = {{ 1:'i', 2:'si', 3:'ü', 4:'ü', 5:'i', 6:'sı', 7:'si', 8:'i', 9:'u' }};
            return (n % 10 === 0) ? (o[n % 100] || 'i') : (b[n % 10] || 'i');
          }};
          wlSepetHtml = '<div class="sepet-warn">🧩 <b>Tek Sepet Uyarısı:</b> Takip listendeki hisselerin <b>%' + sPct + '</b>&rsquo;' + trEk(sPct) + ' (' + topN + '/' + list.length + ') <b>' + escH(topS) + '</b> sektöründe.</div>';
        }}
      }}
      var rows = list.map(function(it) {{
        if (it.missing) {{
          return '<div class="wl-row">'
            + '<div><b class="mono" style="color:#fff;">' + escH(it.s) + '</b> <span class="sub">Veri yok</span></div>'
            + '<div style="grid-column:span 3;"></div>'
            + '<button type="button" class="wl-rm" data-sym="' + escH(it.s) + '" onclick="event.stopPropagation();toggleWatch(this.dataset.sym)">✕</button>'
            + '</div>';
        }}
        var skClr = it.p >= 80 ? '#a3e635' : (it.p >= 70 ? '#22d3ee' : (it.p >= 55 ? '#fbbf24' : '#fb7185'));
        var gpTxt = it.gp != null ? ((it.gp >= 0 ? '+' : '') + Number(it.gp).toFixed(2) + '%') : '';
        var gpCls = it.gp > 0 ? 'dist-pos' : (it.gp < 0 ? 'dist-neg' : 'dist-flat');
        var e34Txt = it.e34p != null ? ('E34 ' + (it.e34p >= 0 ? '+' : '') + Number(it.e34p).toFixed(1) + '%') : '—';
        var stLbl = it.dk === 'ILK10_HAZIR' ? '🟢 HAZIR' : (it.dk === 'ILK10_IZLEME' ? '🟡 İZLEME' : (it.dk === 'TARAMADA' ? '⚡ TARAMA' : (it.dk === 'VETOLU' ? '🛡️ VETO' : (it.dk === 'GLOBAL_DISI' ? '🚫 FİLTRE DIŞI' : '—'))));
        return '<div class="wl-row" data-sym="' + escH(it.s) + '" onclick="closeWatchlist(true);openRontgen(this.dataset.sym)">'
          + '<div><b class="mono" style="font-size:13.5px;color:#fff;">' + escH(it.s) + '</b> <span class="mono" style="font-weight:800;color:' + skClr + ';margin-left:5px;">' + it.p + '</span><div class="sub">' + escH(it.sec || '') + '</div></div>'
          + '<div class="mono"><b style="color:#fff;">' + (it.f != null ? Number(it.f).toFixed(2) + ' ₺' : '—') + '</b><div class="sub ' + gpCls + '">' + gpTxt + '</div></div>'
          + '<div class="mono" style="color:#cbd5e1;">' + e34Txt + '<div class="sub">' + (it.rr != null ? (it.rr + 'R') : '—') + '</div></div>'
          + '<div style="font-size:11.5px;font-weight:700;color:#e2e8f0;">' + stLbl + '</div>'
          + '<button type="button" class="wl-rm" data-sym="' + escH(it.s) + '" title="Çıkar" onclick="event.stopPropagation();toggleWatch(this.dataset.sym)">✕</button>'
          + '</div>';
      }}).join('');
      md.innerHTML = hdr + wlSepetHtml + '<div class="wl-list">' + rows + '</div>'
        + '<div class="rg-foot"><span>🕒 Veri: ' + escH(RG_DATA.updated_at || '') + '</span><span>ESC ile kapat</span></div>';
    }}
    function openWatchlist() {{
      closeSearchDrop();
      var wov = document.getElementById('wl-overlay');
      if (!wov) return;
      renderWatchlistBody();
      wov.classList.add('open');
    }}
    function renderXu100Rontgen() {{
      var slot = document.getElementById('xu-rg-slot');
      if (!slot || !XU100_RG || !XU100_RG.f) return;
      var x = XU100_RG;
      var v = x.viz || {{}};
      var kArr = v.k || [0, 0, 0, 0];
      var oArr = v.o || [0, 0, 0, 0];
      var kvSigs = [
        {{ t: '4S ST', st: kArr[0] ? 2 : 0 }},
        {{ t: '4S T3', st: kArr[1] ? 2 : 0 }},
        {{ t: '4S E34', st: kArr[2] ? 2 : 0 }},
        {{ t: '4S MACD', st: kArr[3] ? 2 : 0 }}
      ];
      var ovSigs = [
        {{ t: '1H T3', st: oArr[0] }},
        {{ t: 'EMA200', st: oArr[1] ? 2 : 0 }},
        {{ t: '1G E34', st: oArr[2] ? 2 : 0 }},
        {{ t: '1G ST', st: oArr[3] ? 2 : 0 }}
      ];
      var ladH = _rgLadderHtml(x, true);
      var kvH = _rgVadeCard('kv', '⏱️ KISA VADE (BIST 100 · 4 SAATLİK)', v.ks, kvSigs, '4S RSI', x.rsi, v.kb, '');
      var ovH = _rgVadeCard('ov', '🗓️ ORTA VADE (BIST 100 · 1G &amp; 1H)', v.os, ovSigs, '1G RSI', x.drsi, v.ob, '');
      slot.innerHTML = ladH + '<div class="rg-vade-grid">' + kvH + ovH + '</div>';
    }}
    renderXu100Rontgen();
    syncWatchUI();
  </script>
</body>
</html>"""


# =====================================================================
# 9) GOOGLE E-TABLOLAR OTOMATİK AKTARIM (6 AYRI SEKME + ÖZET KARNE)
# =====================================================================

GRUP_SIRASI = ["ANA", "DÜŞEN", "TD", "KARMA", "MALİBABA"]


def _gs_renk(r, g, b):
    return {"red": r / 255.0, "green": g / 255.0, "blue": b / 255.0}


def _gs_retry(fn, *args, **kwargs):
    """Google Sheets API 429/5xx ve gecici ag hatalari icin 3 denemeli ustel bekleme sarmalayicisi."""
    son_hata = None
    for deneme in range(3):
        try:
            return fn(*args, **kwargs)
        except Exception as e:
            son_hata = e
            err_s = str(e)
            gecici = any(k in err_s for k in ("429", "500", "502", "503", "504", "RESOURCE_EXHAUSTED", "Read timed out", "ConnectionError", "RemoteDisconnected"))
            if gecici and deneme < 2:
                time.sleep(2.5 * (deneme + 1))
                continue
            raise
    raise son_hata


def _gs_guvenli_guncelle(ws, aralik: str, veriler: list):
    def _do():
        try:
            return ws.update(values=veriler, range_name=aralik, value_input_option="USER_ENTERED")
        except TypeError:
            return ws.update(aralik, veriler, value_input_option="USER_ENTERED")
    return _gs_retry(_do)


def _gs_ayirac_bul(sh) -> str:
    try:
        meta = sh.fetch_sheet_metadata()
        locale = str(meta.get("properties", {}).get("locale", "tr_TR")).lower()
    except Exception:
        locale = "tr_TR"
    noktali = (
        "tr", "de", "fr", "es", "it", "pt", "nl", "ru", "pl",
        "sv", "da", "fi", "no", "cs", "hu", "ro", "el", "uk",
        "bg", "sk", "hr", "sl", "vi", "id",
    )
    return ";" if locale.startswith(noktali) else ","


def _gs_gruplari_birlestir(eski: str, yeni_liste: list) -> str:
    parcalar = {x.strip().upper() for x in eski.split("+") if x.strip()}
    for g in yeni_liste:
        g_t = g.strip().upper()
        if g_t:
            parcalar.add(g_t)
    if "EK" in parcalar or "EK 4" in parcalar:
        parcalar.discard("EK")
        parcalar.discard("EK 4")
        parcalar.add("KARMA")
    sirali = [g for g in GRUP_SIRASI if g in parcalar]
    diger = sorted(parcalar - set(sirali))
    return " + ".join(sirali + diger)


def _gs_strateji_birlestir(eski: str, yeni_liste: list) -> str:
    sonuc = [x.strip() for x in eski.split("+") if x.strip()]
    for st in yeni_liste:
        st_t = st.strip()
        if st_t and st_t not in sonuc:
            sonuc.append(st_t)
    return " + ".join(sonuc)


def _gs_kurallari_temizle(sh, sid: int):
    try:
        meta = sh.fetch_sheet_metadata()
        smeta = next((s for s in meta.get("sheets", []) if s.get("properties", {}).get("sheetId") == sid), {})
        temizlik = [{"deleteConditionalFormatRule": {"sheetId": sid, "index": 0}} for _ in range(len(smeta.get("conditionalFormats", [])))]
        for b in smeta.get("bandedRanges", []):
            temizlik.append({"deleteBanding": {"bandedRangeId": b["bandedRangeId"]}})
        if temizlik:
            sh.batch_update({"requests": temizlik})
    except Exception:
        pass


def _gs_genislikler(sid: int, px_list: list) -> list:
    return [
        {
            "updateDimensionProperties": {
                "range": {"sheetId": sid, "dimension": "COLUMNS", "startIndex": i, "endIndex": i + 1},
                "properties": {"pixelSize": px},
                "fields": "pixelSize",
            }
        }
        for i, px in enumerate(px_list)
    ]


AILE_SIRASI = ["DİP & TD", "SIKIŞMA", "KIRILIM", "TREND & RS", "MALİBABA"]


def _strateji_aileleri_bul(stratejiler: list) -> list:
    """Strateji adlarini 5 bagimsiz teknik aileye ayirir (ayni ailedeki cift sayimi engeller)."""
    aileler = set()
    for st in stratejiler:
        u = str(st).upper()
        if "ÇİFTE ONAY" in u or "CIFTE ONAY" in u:
            aileler.add("DİP & TD")
            aileler.add("SIKIŞMA")
            continue
        if ("DİP" in u) or ("DIP" in u) or ("DİPBOOM" in u) or ("DIPBOOM" in u) or u.startswith("TD"):
            aileler.add("DİP & TD")
        if ("SIKIŞMA" in u) or ("SIKISMA" in u) or ("SQUEEZE" in u) or ("VCP" in u):
            aileler.add("SIKIŞMA")
        if ("DÜŞEN" in u) or ("DUSEN" in u):
            aileler.add("KIRILIM")
        if ("PULLBACK" in u) or ("ÜÇLÜ" in u) or ("UCLU" in u) or ("LİDER" in u) or ("LIDER" in u) or ("(RS)" in u):
            aileler.add("TREND & RS")
        if ("MALİBABA" in u) or ("MALIBABA" in u):
            aileler.add("MALİBABA")
    return [a for a in AILE_SIRASI if a in aileler]


def _gs_tum_sinyalleri_birlestir(ana_df, ek_df, dk_results, td_sonuclar, rsi_haritasi, tr_time, malibaba_df=None) -> list:
    """5 grubu (ANA, DUSEN, TD, KARMA, MALİBABA) sembol bazinda tek satirda birlestirir ve bagimsiz aileleri hesaplar."""
    birlesik = {}

    def ekle(sembol: str, grup: str, stratejiler: list, fiyat: float, mum: str):
        s = sembol.strip().upper()
        if not s or not np.isfinite(fiyat) or fiyat <= 0:
            return
        if s not in birlesik:
            birlesik[s] = {
                "MUM": mum,
                "SEMBOL": s,
                "GRUPLAR": [],
                "STRATEJILER": [],
                "FIYAT": float(fiyat),
                "RSI": rsi_haritasi.get(s, ""),
            }
        if grup not in birlesik[s]["GRUPLAR"]:
            birlesik[s]["GRUPLAR"].append(grup)
        for st in stratejiler:
            st_t = st.strip()
            if st_t and st_t not in birlesik[s]["STRATEJILER"]:
                birlesik[s]["STRATEJILER"].append(st_t)

    # 1) ANA GRUBU (DİP TARAMA + EMA SIKIŞMA)
    if ana_df is not None and not ana_df.empty:
        for _, r in ana_df.iterrows():
            ekle(str(r["SEMBOL"]), "ANA", [str(r["STRATEJI"])], float(r["FIYAT"]), str(r["MUM ZAMANI"]))

    # 2) DÜŞEN KIRILIMI GRUBU (HAFTALIK > GÜNLÜK > 4S > 1S)
    for tf_ad in ("HAFTALIK", "GÜNLÜK", "4S", "1S"):
        for it in dk_results.get(tf_ad, []):
            ekle(str(it["Hisse"]), "DÜŞEN", [f"DÜŞEN ({tf_ad})"], float(it["Fiyat"]), it.get("İlk Tespit", tr_time))

    # 3) TD SEQUENTIAL GRUBU (Günlük & Haftalık)
    for r in td_sonuclar:
        per = "1G" if r["Periyot"] == "Günlük" else "1H"
        st_etiketleri = []
        if "9-13-9" in r["Sinyal"]:
            st_etiketleri.append(f"TD 9-13-9 ({per})")
        if "T-AL" in r["Sinyal"]:
            st_etiketleri.append(f"TD T-AL ({per})")
        ekle(str(r["Hisse"]), "TD", st_etiketleri or [f"TD ({per})"], float(r["Son Fiyat"]), r.get("İlk Tespit", tr_time))

    # 4) KARMA TARAMA GRUBU
    if ek_df is not None and not ek_df.empty:
        for _, r in ek_df.iterrows():
            st_list = [x.strip() for x in str(r["STRATEJILER"]).split("+") if x.strip()]
            ekle(str(r["SEMBOL"]), "KARMA", st_list, float(r["FIYAT"]), str(r["MUM ZAMANI"]))

    # 5) MALİBABA GRUBU (1G EMA34 Taze Kalkis / Cizgide)
    if malibaba_df is not None and not malibaba_df.empty:
        for _, r in malibaba_df.iterrows():
            dur_lbl = str(r.get("DURUM", "")).strip()
            st_lbl = f"MALİBABA ({dur_lbl})" if dur_lbl else "MALİBABA"
            ekle(str(r["SEMBOL"]), "MALİBABA", [st_lbl], float(r["FIYAT"]), str(r["MUM ZAMANI"]))

    sonuc = []
    for item in birlesik.values():
        item["GRUP_STR"] = _gs_gruplari_birlestir("", item["GRUPLAR"])
        item["AILELER"] = _strateji_aileleri_bul(item["STRATEJILER"])
        item["AILE_STR"] = " + ".join(item["AILELER"]) if item["AILELER"] else item["GRUP_STR"]
        sonuc.append(item)

    # Önce çoklu bağımsız ailede çıkanlar, sonra ANA -> DÜŞEN -> TD -> KARMA
    def sira_anahtari(x):
        coklu = 0 if len(x["AILELER"]) >= 2 else 1
        ilk_grup = min(GRUP_SIRASI.index(g) if g in GRUP_SIRASI else 9 for g in x["GRUPLAR"])
        return (coklu, -len(x["AILELER"]), ilk_grup, x["SEMBOL"])

    return sorted(sonuc, key=sira_anahtari)


GSHEET_SEKME_KOLONLARI = [
    "TARAMA TARİHİ",
    "SEMBOL",
    "STRATEJİ",
    "TARAMA FİYATI",
    "GÜNCEL FİYAT (15DK)",
    "FARK %",
    "GÜNLÜK %",
    "RSI 14",
    "GRAFİK",
    "NOTUM",
]

# (Sekme Adi, Banner Basligi, Tab/Aksan Rengi RGB)
GSHEET_SEKMELER = [
    ("FATHERPRO_ILK10", "🧠 FATHERPRO İLK10 (PRO v5 · ALIM HAZIR & İZLEME)",         (8, 145, 178)),
    ("DUSEN_KIRILIMI",  "📊 FATHERPRO · DÜŞEN KIRILIMI (1S · 4S · 1G · 1H)",       (234, 88, 12)),
    ("DIP_VE_EMA",      "🚀 FATHERPRO · DİP TARAMA & EMA SIKIŞMA (4S)",             (2, 132, 199)),
    ("TD_SEQUENTIAL",   "🎯 FATHERPRO · TD SEQUENTIAL (9-13-9 & T-AL)",             (5, 150, 105)),
    ("KARMA_TARAMA",    "🧪 FATHERPRO · KARMA TARAMA (VCP · 1G ÜÇLÜ · DİPBOOM · 4S)", (124, 58, 237)),
    ("MALIBABA",        "🔥 FATHERPRO · MALİBABA PRO (1G EMA34 -%0.5..+%3.5)",     (101, 163, 13)),
]


def _gs_sekme_satir_formulleri(satir_no: int, sep: str) -> tuple:
    f_guncel = f'=IFERROR(GOOGLEFINANCE("IST:"&B{satir_no}{sep}"price"){sep}"")'
    f_fark = f'=IF(AND(ISNUMBER(E{satir_no}){sep}ISNUMBER(D{satir_no}){sep}D{satir_no}>0){sep}(E{satir_no}-D{satir_no})/D{satir_no}{sep}"")'
    f_gunluk = f'=IFERROR(GOOGLEFINANCE("IST:"&B{satir_no}{sep}"changepct")/100{sep}"")'
    f_link = f'=HYPERLINK("https://tr.tradingview.com/chart/?symbol=BIST:"&B{satir_no}&"&interval=D"{sep}"Günlük ↗")'
    return f_guncel, f_fark, f_gunluk, f_link


def _gs_kayit_saati_mi(simdi_ist: datetime) -> bool:
    """BIST tatillerinde False; normal gunde yalnizca gun sonu 18:15-19:30, yarim gunde 12:45-13:45 arasi True."""
    if _bist_tatil_mi(simdi_ist.date()):
        return False
    dk = simdi_ist.hour * 60 + simdi_ist.minute
    if _bist_yarim_gun_mu(simdi_ist.date()):
        return (12 * 60 + 45) <= dk <= (13 * 60 + 45)
    return (18 * 60 + 15) <= dk <= (19 * 60 + 30)


def _gs_modern_sekme_tasarla(sh, ws, banner_baslik: str, rgb: tuple, sekme_index: int):
    sid = ws.id
    max_r = max(ws.row_count, 400)
    _gs_kurallari_temizle(sh, sid)

    # Satır 1: Banner, Satır 2: Kolon başlıkları
    _gs_guvenli_guncelle(ws, "A1:J2", [
        [banner_baslik, "", "", "", "", "", "", "", "", ""],
        GSHEET_SEKME_KOLONLARI,
    ])

    ince = {"style": "SOLID", "width": 1, "color": _gs_renk(226, 232, 240)}
    aksan_alt = {"style": "SOLID_MEDIUM", "width": 2, "color": _gs_renk(*rgb)}

    istekler = [
        # Sekme rengi + kılavuz çizgilerini gizle + sekme sırası + 2 satır dondur
        {
            "updateSheetProperties": {
                "properties": {
                    "sheetId": sid,
                    "index": sekme_index,
                    "tabColor": _gs_renk(*rgb),
                    "gridProperties": {"hideGridlines": True, "frozenRowCount": 2},
                },
                "fields": "index,tabColor,gridProperties.hideGridlines,gridProperties.frozenRowCount",
            }
        },
        # Satır 1 birleştir (A1:J1 banner)
        {"unmergeCells": {"range": {"sheetId": sid, "startRowIndex": 0, "endRowIndex": 1, "startColumnIndex": 0, "endColumnIndex": 10}}},
        {"mergeCells": {"range": {"sheetId": sid, "startRowIndex": 0, "endRowIndex": 1, "startColumnIndex": 0, "endColumnIndex": 10}, "mergeType": "MERGE_ALL"}},
        # Satır yükseklikleri (Banner 42px, Kolon 32px, Veri 30px)
        {"updateDimensionProperties": {"range": {"sheetId": sid, "dimension": "ROWS", "startIndex": 0, "endIndex": 1}, "properties": {"pixelSize": 42}, "fields": "pixelSize"}},
        {"updateDimensionProperties": {"range": {"sheetId": sid, "dimension": "ROWS", "startIndex": 1, "endIndex": 2}, "properties": {"pixelSize": 32}, "fields": "pixelSize"}},
        {"updateDimensionProperties": {"range": {"sheetId": sid, "dimension": "ROWS", "startIndex": 2, "endIndex": max_r}, "properties": {"pixelSize": 30}, "fields": "pixelSize"}},
        # Genel font ve dikey ortalama (endRowIndex acik: 400+ satirda otomatik devam eder)
        {"repeatCell": {"range": {"sheetId": sid, "startRowIndex": 0, "startColumnIndex": 0, "endColumnIndex": 10}, "cell": {"userEnteredFormat": {"verticalAlignment": "MIDDLE", "textFormat": {"fontFamily": "Inter", "fontSize": 10, "foregroundColor": _gs_renk(30, 41, 59)}}}, "fields": "userEnteredFormat(verticalAlignment,textFormat)"}},
        # Banner stili (Koyu lacivert + beyaz 12pt + altta aksan rengi şerit)
        {"repeatCell": {"range": {"sheetId": sid, "startRowIndex": 0, "endRowIndex": 1, "startColumnIndex": 0, "endColumnIndex": 10}, "cell": {"userEnteredFormat": {"backgroundColor": _gs_renk(15, 23, 42), "horizontalAlignment": "LEFT", "textFormat": {"foregroundColor": _gs_renk(248, 250, 252), "bold": True, "fontSize": 12}}}, "fields": "userEnteredFormat(backgroundColor,horizontalAlignment,textFormat)"}},
        {"updateBorders": {"range": {"sheetId": sid, "startRowIndex": 0, "endRowIndex": 1, "startColumnIndex": 0, "endColumnIndex": 10}, "bottom": aksan_alt}},
        # Kolon başlıkları (Koyu slate #1E293B)
        {"repeatCell": {"range": {"sheetId": sid, "startRowIndex": 1, "endRowIndex": 2, "startColumnIndex": 0, "endColumnIndex": 10}, "cell": {"userEnteredFormat": {"backgroundColor": _gs_renk(30, 41, 59), "horizontalAlignment": "CENTER", "textFormat": {"foregroundColor": _gs_renk(226, 232, 240), "bold": True, "fontSize": 9}}}, "fields": "userEnteredFormat(backgroundColor,horizontalAlignment,textFormat)"}},
        # Yumuşak ince kenarlıklar (tablo alanı sonuna kadar açık)
        {"updateBorders": {"range": {"sheetId": sid, "startRowIndex": 1, "startColumnIndex": 0, "endColumnIndex": 10}, "top": ince, "bottom": ince, "left": ince, "right": ince, "innerHorizontal": ince, "innerVertical": ince}},
        # Tarih (A)
        {"repeatCell": {"range": {"sheetId": sid, "startRowIndex": 2, "startColumnIndex": 0, "endColumnIndex": 1}, "cell": {"userEnteredFormat": {"horizontalAlignment": "CENTER", "textFormat": {"foregroundColor": _gs_renk(100, 116, 139), "fontSize": 9}}}, "fields": "userEnteredFormat(horizontalAlignment,textFormat)"}},
        # Sembol (B)
        {"repeatCell": {"range": {"sheetId": sid, "startRowIndex": 2, "startColumnIndex": 1, "endColumnIndex": 2}, "cell": {"userEnteredFormat": {"horizontalAlignment": "CENTER", "textFormat": {"bold": True, "foregroundColor": _gs_renk(15, 23, 42), "fontSize": 10}}}, "fields": "userEnteredFormat(horizontalAlignment,textFormat)"}},
        # Strateji (C)
        {"repeatCell": {"range": {"sheetId": sid, "startRowIndex": 2, "startColumnIndex": 2, "endColumnIndex": 3}, "cell": {"userEnteredFormat": {"horizontalAlignment": "LEFT", "textFormat": {"foregroundColor": _gs_renk(51, 65, 85), "fontSize": 10}}}, "fields": "userEnteredFormat(horizontalAlignment,textFormat)"}},
        # Fiyatlar (D ve E)
        {"repeatCell": {"range": {"sheetId": sid, "startRowIndex": 2, "startColumnIndex": 3, "endColumnIndex": 5}, "cell": {"userEnteredFormat": {"horizontalAlignment": "RIGHT", "numberFormat": {"type": "NUMBER", "pattern": '#,##0.00" ₺"'}}}, "fields": "userEnteredFormat(horizontalAlignment,numberFormat)"}},
        {"repeatCell": {"range": {"sheetId": sid, "startRowIndex": 2, "startColumnIndex": 4, "endColumnIndex": 5}, "cell": {"userEnteredFormat": {"textFormat": {"bold": True, "foregroundColor": _gs_renk(15, 23, 42)}}}, "fields": "userEnteredFormat.textFormat"}},
        # Fark % (F) ve Günlük % (G)
        {"repeatCell": {"range": {"sheetId": sid, "startRowIndex": 2, "startColumnIndex": 5, "endColumnIndex": 7}, "cell": {"userEnteredFormat": {"horizontalAlignment": "CENTER", "numberFormat": {"type": "PERCENT", "pattern": "+0.00%;-0.00%;0.00%"}}}, "fields": "userEnteredFormat(horizontalAlignment,numberFormat)"}},
        # RSI (H) ve Grafik (I)
        {"repeatCell": {"range": {"sheetId": sid, "startRowIndex": 2, "startColumnIndex": 7, "endColumnIndex": 9}, "cell": {"userEnteredFormat": {"horizontalAlignment": "CENTER"}}, "fields": "userEnteredFormat.horizontalAlignment"}},
        {"repeatCell": {"range": {"sheetId": sid, "startRowIndex": 2, "startColumnIndex": 7, "endColumnIndex": 8}, "cell": {"userEnteredFormat": {"numberFormat": {"type": "NUMBER", "pattern": "0.0"}}}, "fields": "userEnteredFormat.numberFormat"}},
        # Zebra satırlar
        {"addBanding": {"bandedRange": {"range": {"sheetId": sid, "startRowIndex": 2, "startColumnIndex": 0, "endColumnIndex": 10}, "rowProperties": {"firstBandColor": _gs_renk(255, 255, 255), "secondBandColor": _gs_renk(248, 250, 252)}}}},
        # Koşullu biçimlendirme: Fark % (F) yeşil / kırmızı rozet
        {"addConditionalFormatRule": {"rule": {"ranges": [{"sheetId": sid, "startRowIndex": 2, "startColumnIndex": 5, "endColumnIndex": 6}], "booleanRule": {"condition": {"type": "NUMBER_GREATER", "values": [{"userEnteredValue": "0"}]}, "format": {"backgroundColor": _gs_renk(209, 250, 229), "textFormat": {"foregroundColor": _gs_renk(6, 95, 70), "bold": True}}}}, "index": 0}},
        {"addConditionalFormatRule": {"rule": {"ranges": [{"sheetId": sid, "startRowIndex": 2, "startColumnIndex": 5, "endColumnIndex": 6}], "booleanRule": {"condition": {"type": "NUMBER_LESS", "values": [{"userEnteredValue": "0"}]}, "format": {"backgroundColor": _gs_renk(254, 226, 226), "textFormat": {"foregroundColor": _gs_renk(153, 27, 27), "bold": True}}}}, "index": 1}},
        # Günlük % (G) yeşil / kırmızı yazı
        {"addConditionalFormatRule": {"rule": {"ranges": [{"sheetId": sid, "startRowIndex": 2, "startColumnIndex": 6, "endColumnIndex": 7}], "booleanRule": {"condition": {"type": "NUMBER_GREATER", "values": [{"userEnteredValue": "0"}]}, "format": {"textFormat": {"foregroundColor": _gs_renk(5, 150, 105), "bold": True}}}}, "index": 2}},
        {"addConditionalFormatRule": {"rule": {"ranges": [{"sheetId": sid, "startRowIndex": 2, "startColumnIndex": 6, "endColumnIndex": 7}], "booleanRule": {"condition": {"type": "NUMBER_LESS", "values": [{"userEnteredValue": "0"}]}, "format": {"textFormat": {"foregroundColor": _gs_renk(220, 38, 38), "bold": True}}}}, "index": 3}},
        # Filtre sadece 2. satırdan başlar (1. satır banner merge olduğu için çakışmaz)
        {"setBasicFilter": {"filter": {"range": {"sheetId": sid, "startRowIndex": 1, "startColumnIndex": 0, "endColumnIndex": 10}}}},
    ]
    c_genislik = 480 if ws.title == "FATHERPRO_ILK10" else 360
    istekler += _gs_genislikler(sid, [145, 95, c_genislik, 130, 145, 115, 105, 80, 110, 220])
    sh.batch_update({"requests": istekler})


def _gs_gun_normalize(tarih_h: str) -> str:
    """Google Sheets tarih hucresini (dd.mm.yyyy, d.m.yyyy, yyyy-mm-dd, d/m/yyyy, m/d/yyyy) dd.mm.yyyy formatina cevirir."""
    t = str(tarih_h or "").strip().lstrip("'")
    if not t:
        return ""
    ilk = t.replace("T", " ").split()[0]
    for fmt in ("%d.%m.%Y", "%Y-%m-%d", "%d/%m/%Y", "%m/%d/%Y"):
        try:
            return datetime.strptime(ilk, fmt).strftime("%d.%m.%Y")
        except ValueError:
            continue
    return ilk[:10]


def _gs_sekmeye_yaz(ws, kayitlar: list, sep: str, ustune_yaz: bool = False) -> tuple:
    """Verilen sekmenin 3. satirindan itibaren yeni hisseleri ekler; ayni gun icinde tekillestirir, farkli gunde yeni satir acar."""
    mevcut = _gs_retry(ws.get_all_values)
    mevcut_gun_harita = {}
    mevcut_anahtar = set()
    son_dolu = 2

    for idx, row in enumerate(mevcut[2:], start=3):
        if len(row) >= 2 and row[1].strip():
            son_dolu = idx
            tarih_h = row[0].strip()
            gun_k = _gs_gun_normalize(tarih_h)
            sem = row[1].strip().upper()
            mevcut_gun_harita[(gun_k, sem)] = {"satir": idx, "strateji": row[2].strip() if len(row) > 2 else ""}
            mevcut_anahtar.add((tarih_h, sem))

    yeni_satirlar = []
    guncelle_c = []
    satir_no = son_dolu + 1

    for it in kayitlar:
        s = it["SEMBOL"].strip().upper()
        mum = str(it["MUM"]).strip()
        gun_k = _gs_gun_normalize(mum)
        st_liste = it["STRATEJILER"]
        try:
            _f_raw = float(it["FIYAT"])
            f_yaz = round(_f_raw, 2) if np.isfinite(_f_raw) else ""
        except Exception:
            f_yaz = ""
        try:
            _r_val = it.get("RSI", "")
            r_yaz = round(float(_r_val), 2) if (_r_val != "" and _r_val is not None and np.isfinite(float(_r_val))) else ""
        except Exception:
            r_yaz = ""

        if AYNI_GUN_TEKRAR_EKLEME and (gun_k, s) in mevcut_gun_harita:
            # FATHERPRO_ILK10 / MALIBABA (ustune_yaz=True): Ayni gun ilk kaydin giris fiyati (D) ile stop/hedefi (C) celismesin diye kilitli tut
            if ustune_yaz:
                continue
            eski = mevcut_gun_harita[(gun_k, s)]
            yeni_st = _gs_strateji_birlestir(eski["strateji"], st_liste)
            if yeni_st != eski["strateji"]:
                if eski["satir"] >= son_dolu + 1:
                    yeni_satirlar[eski["satir"] - (son_dolu + 1)][2] = yeni_st
                else:
                    guncelle_c.append({"range": f"C{eski['satir']}", "values": [[yeni_st]]})
                eski["strateji"] = yeni_st
            continue

        if (mum, s) in mevcut_anahtar:
            continue

        fg, ff, fgn, fl = _gs_sekme_satir_formulleri(satir_no, sep)
        st_str = " + ".join(st_liste)
        # Basina tek tirnak ekleyerek USER_ENTERED locale donusumunun tarih anahtarini bozmasini onle
        yeni_satirlar.append([
            f"'{mum}", s, st_str, f_yaz,
            fg, ff, fgn, r_yaz, fl, "",
        ])
        mevcut_gun_harita[(gun_k, s)] = {"satir": satir_no, "strateji": st_str}
        mevcut_anahtar.add((mum, s))
        satir_no += 1

    if yeni_satirlar:
        bitis = (son_dolu + 1) + len(yeni_satirlar) - 1
        if bitis > ws.row_count:
            ws.add_rows(bitis - ws.row_count + 200)
        _gs_guvenli_guncelle(ws, f"A{son_dolu + 1}:J{bitis}", yeni_satirlar)

    if guncelle_c:
        _gs_retry(ws.batch_update, guncelle_c, value_input_option="USER_ENTERED")

    return len(yeni_satirlar), len(guncelle_c)


def _gs_ozet_karne_hazirla(sh, sep: str, tr_time: str):
    import gspread
    try:
        ws = sh.worksheet("OZET_KARNE")
    except gspread.WorksheetNotFound:
        ws = sh.add_worksheet(title="OZET_KARNE", rows=30, cols=8)

    banner = [[f"🏆 FATHERPRO TARAMA MERKEZİ · CANLI PERFORMANS KARNESİ (Son Kontrol: {tr_time})", "", "", "", "", "", "", ""]]
    baslik = [[
        "TARAMA GRUBU", "HİSSE SAYISI", "ARTIDA", "EKSİDE",
        "KAZANMA ORANI", "ORT. FARK %", "EN İYİ %", "EN KÖTÜ %",
    ]]

    satirlar = []
    gorunen_isimler = [
        ("FATHERPRO_ILK10", "🧠 FATHERPRO İLK10 (PRO v5)"),
        ("DUSEN_KIRILIMI",  "📊 DÜŞEN KIRILIMI"),
        ("DIP_VE_EMA",      "🚀 DİP TARAMA & EMA SIKIŞMA"),
        ("TD_SEQUENTIAL",   "🎯 TD SEQUENTIAL"),
        ("KARMA_TARAMA",    "🧪 KARMA TARAMA (VCP · 1G Üçlü · DİPBOOM)"),
        ("MALIBABA",        "🔥 MALİBABA PRO (1G EMA34)"),
    ]

    for idx, (sekme, ad) in enumerate(gorunen_isimler, start=3):
        satirlar.append([
            ad,
            f"=COUNTA('{sekme}'!B3:B)",
            f'=COUNTIF(\'{sekme}\'!F3:F{sep}">0")',
            f'=COUNTIF(\'{sekme}\'!F3:F{sep}"<0")',
            f'=IF((C{idx}+D{idx})>0{sep}C{idx}/(C{idx}+D{idx}){sep}"")',
            f'=IF(COUNT(\'{sekme}\'!F3:F)>0{sep}AVERAGE(\'{sekme}\'!F3:F){sep}"")',
            f'=IF(COUNT(\'{sekme}\'!F3:F)>0{sep}MAX(\'{sekme}\'!F3:F){sep}"")',
            f'=IF(COUNT(\'{sekme}\'!F3:F)>0{sep}MIN(\'{sekme}\'!F3:F){sep}"")',
        ])

    t_row = 3 + len(satirlar)
    toplam_pay = " + ".join(f"IFERROR(SUM('{sekme}'!F3:F){sep}0)" for sekme, _ in gorunen_isimler)
    toplam_payda = " + ".join(f"COUNT('{sekme}'!F3:F)" for sekme, _ in gorunen_isimler)
    satirlar.append([
        "GENEL ÖZET (TÜM SEKMELER)",
        f"=SUM(B3:B{t_row - 1})",
        f"=SUM(C3:C{t_row - 1})",
        f"=SUM(D3:D{t_row - 1})",
        f'=IF((C{t_row}+D{t_row})>0{sep}C{t_row}/(C{t_row}+D{t_row}){sep}"")',
        f'=IF(({toplam_payda})>0{sep}({toplam_pay})/({toplam_payda}){sep}"")',
        f'=IF(COUNT(G3:G{t_row - 1})>0{sep}MAX(G3:G{t_row - 1}){sep}"")',
        f'=IF(COUNT(H3:H{t_row - 1})>0{sep}MIN(H3:H{t_row - 1}){sep}"")',
    ])

    not_satiri = [["ℹ️ Kayıtlar yalnızca 18:27 resmi gün sonu kapanışında otomatik eklenir. Genel Ort. Fark % hisse sayısına göre ağırlıklı hesaplanır.", "", "", "", "", "", "", ""]]

    # Eski 7 satirlik karneden alt satirlarda kalinti kalmasin diye temizle, sonra uzerine yaz
    _gs_retry(ws.batch_clear, [f"A{t_row + 2}:H{t_row + 6}"])
    _gs_guvenli_guncelle(ws, f"A1:H{t_row + 2}", banner + baslik + satirlar + [[""] * 8] + not_satiri)

    sid = ws.id
    _gs_kurallari_temizle(sh, sid)
    ince = {"style": "SOLID", "width": 1, "color": _gs_renk(226, 232, 240)}
    altin = {"style": "SOLID_MEDIUM", "width": 2, "color": _gs_renk(245, 158, 11)}
    koyu = {"style": "SOLID_MEDIUM", "width": 2, "color": _gs_renk(15, 23, 42)}

    istekler = [
        {
            "updateSheetProperties": {
                "properties": {
                    "sheetId": sid,
                    "index": 0,
                    "tabColor": _gs_renk(245, 158, 11),
                    "gridProperties": {"hideGridlines": True, "frozenRowCount": 2},
                },
                "fields": "index,tabColor,gridProperties.hideGridlines,gridProperties.frozenRowCount",
            }
        },
        {"unmergeCells": {"range": {"sheetId": sid, "startRowIndex": 0, "endRowIndex": 1, "startColumnIndex": 0, "endColumnIndex": 8}}},
        {"mergeCells": {"range": {"sheetId": sid, "startRowIndex": 0, "endRowIndex": 1, "startColumnIndex": 0, "endColumnIndex": 8}, "mergeType": "MERGE_ALL"}},
        {"unmergeCells": {"range": {"sheetId": sid, "startRowIndex": 2, "endRowIndex": t_row + 6, "startColumnIndex": 0, "endColumnIndex": 8}}},
        {"mergeCells": {"range": {"sheetId": sid, "startRowIndex": t_row + 1, "endRowIndex": t_row + 2, "startColumnIndex": 0, "endColumnIndex": 8}, "mergeType": "MERGE_ALL"}},
        {"repeatCell": {"range": {"sheetId": sid, "startRowIndex": t_row + 2, "endRowIndex": t_row + 6, "startColumnIndex": 0, "endColumnIndex": 8}, "cell": {"userEnteredFormat": {}}, "fields": "userEnteredFormat"}},
        {"updateDimensionProperties": {"range": {"sheetId": sid, "dimension": "ROWS", "startIndex": 0, "endIndex": 1}, "properties": {"pixelSize": 44}, "fields": "pixelSize"}},
        {"updateDimensionProperties": {"range": {"sheetId": sid, "dimension": "ROWS", "startIndex": 1, "endIndex": 2}, "properties": {"pixelSize": 32}, "fields": "pixelSize"}},
        {"updateDimensionProperties": {"range": {"sheetId": sid, "dimension": "ROWS", "startIndex": 2, "endIndex": t_row}, "properties": {"pixelSize": 34}, "fields": "pixelSize"}},
        {"repeatCell": {"range": {"sheetId": sid, "startRowIndex": 0, "endRowIndex": t_row + 2, "startColumnIndex": 0, "endColumnIndex": 8}, "cell": {"userEnteredFormat": {"verticalAlignment": "MIDDLE", "horizontalAlignment": "CENTER", "textFormat": {"fontFamily": "Inter", "fontSize": 10}}}, "fields": "userEnteredFormat(verticalAlignment,horizontalAlignment,textFormat)"}},
        {"repeatCell": {"range": {"sheetId": sid, "startRowIndex": 0, "endRowIndex": 1, "startColumnIndex": 0, "endColumnIndex": 8}, "cell": {"userEnteredFormat": {"backgroundColor": _gs_renk(15, 23, 42), "horizontalAlignment": "LEFT", "textFormat": {"foregroundColor": _gs_renk(252, 211, 77), "bold": True, "fontSize": 12}}}, "fields": "userEnteredFormat(backgroundColor,horizontalAlignment,textFormat)"}},
        {"updateBorders": {"range": {"sheetId": sid, "startRowIndex": 0, "endRowIndex": 1, "startColumnIndex": 0, "endColumnIndex": 8}, "bottom": altin}},
        {"repeatCell": {"range": {"sheetId": sid, "startRowIndex": 1, "endRowIndex": 2, "startColumnIndex": 0, "endColumnIndex": 8}, "cell": {"userEnteredFormat": {"backgroundColor": _gs_renk(30, 41, 59), "textFormat": {"foregroundColor": _gs_renk(226, 232, 240), "bold": True, "fontSize": 9}}}, "fields": "userEnteredFormat(backgroundColor,textFormat)"}},
        {"repeatCell": {"range": {"sheetId": sid, "startRowIndex": 2, "endRowIndex": t_row, "startColumnIndex": 0, "endColumnIndex": 1}, "cell": {"userEnteredFormat": {"horizontalAlignment": "LEFT", "textFormat": {"bold": True, "foregroundColor": _gs_renk(15, 23, 42)}}}, "fields": "userEnteredFormat(horizontalAlignment,textFormat)"}},
        {"updateBorders": {"range": {"sheetId": sid, "startRowIndex": 1, "endRowIndex": t_row, "startColumnIndex": 0, "endColumnIndex": 8}, "top": ince, "bottom": ince, "left": ince, "right": ince, "innerHorizontal": ince, "innerVertical": ince}},
        {"repeatCell": {"range": {"sheetId": sid, "startRowIndex": t_row - 1, "endRowIndex": t_row, "startColumnIndex": 0, "endColumnIndex": 8}, "cell": {"userEnteredFormat": {"backgroundColor": _gs_renk(241, 245, 249), "textFormat": {"bold": True}}}, "fields": "userEnteredFormat(backgroundColor,textFormat)"}},
        {"updateBorders": {"range": {"sheetId": sid, "startRowIndex": t_row - 1, "endRowIndex": t_row, "startColumnIndex": 0, "endColumnIndex": 8}, "top": koyu}},
        {"repeatCell": {"range": {"sheetId": sid, "startRowIndex": t_row + 1, "endRowIndex": t_row + 2, "startColumnIndex": 0, "endColumnIndex": 8}, "cell": {"userEnteredFormat": {"horizontalAlignment": "LEFT", "textFormat": {"foregroundColor": _gs_renk(100, 116, 139), "italic": True, "fontSize": 9}}}, "fields": "userEnteredFormat(horizontalAlignment,textFormat)"}},
        {"repeatCell": {"range": {"sheetId": sid, "startRowIndex": 2, "endRowIndex": t_row, "startColumnIndex": 4, "endColumnIndex": 5}, "cell": {"userEnteredFormat": {"numberFormat": {"type": "PERCENT", "pattern": "0.0%"}}}, "fields": "userEnteredFormat.numberFormat"}},
        {"repeatCell": {"range": {"sheetId": sid, "startRowIndex": 2, "endRowIndex": t_row, "startColumnIndex": 5, "endColumnIndex": 8}, "cell": {"userEnteredFormat": {"numberFormat": {"type": "PERCENT", "pattern": "+0.00%;-0.00%;0.00%"}}}, "fields": "userEnteredFormat.numberFormat"}},
        {"addConditionalFormatRule": {"rule": {"ranges": [{"sheetId": sid, "startRowIndex": 2, "endRowIndex": t_row, "startColumnIndex": 5, "endColumnIndex": 6}], "booleanRule": {"condition": {"type": "NUMBER_GREATER", "values": [{"userEnteredValue": "0"}]}, "format": {"backgroundColor": _gs_renk(209, 250, 229), "textFormat": {"foregroundColor": _gs_renk(6, 95, 70), "bold": True}}}}, "index": 0}},
        {"addConditionalFormatRule": {"rule": {"ranges": [{"sheetId": sid, "startRowIndex": 2, "endRowIndex": t_row, "startColumnIndex": 5, "endColumnIndex": 6}], "booleanRule": {"condition": {"type": "NUMBER_LESS", "values": [{"userEnteredValue": "0"}]}, "format": {"backgroundColor": _gs_renk(254, 226, 226), "textFormat": {"foregroundColor": _gs_renk(153, 27, 27), "bold": True}}}}, "index": 1}},
    ]
    istekler += _gs_genislikler(sid, [270, 115, 95, 95, 135, 125, 110, 110])
    _gs_retry(sh.batch_update, {"requests": istekler})


def _gs_grup_kayitlarini_hazirla(
    ana_df, ek_df, dk_results, td_sonuclar, ilk10_list, rsi_haritasi, tr_time,
    son_islem_gunu=None, malibaba_df=None,
) -> dict:
    # Gece yarisi / hafta sonu manuel force_gsheet calisirse yarinin is gununu kilitlememek icin son_islem_gunu baz alinir
    if son_islem_gunu is not None and tr_time[:10] != son_islem_gunu.strftime("%d.%m.%Y"):
        gs_i10_zaman = f"{son_islem_gunu.strftime('%d.%m.%Y')} 18:27"
    else:
        gs_i10_zaman = tr_time

    # 1) FATHERPRO_ILK10 (PRO v5 · Alım Hazır & İzleme · D1/R1/Stop/Hedef/R:R dahil)
    ilk10_k = []
    for it in (ilk10_list or []):
        dur_k = "ALIM HAZIR" if it.get("DURUM_KOD") == "HAZIR" else "İZLEME"
        sr_i = it.get("SR", {})
        d1_s = f"{sr_i['d1']['fiyat']:.2f}" if sr_i.get("d1") else "-"
        r1_s = f"{sr_i['r1']['fiyat']:.2f}" if sr_i.get("r1") else "-"
        aile_s = str(it.get("AILE_STR", "")).strip()
        aile_ek = f" · {aile_s}" if aile_s else ""
        t1_ek = f"T1:{it['T1_FIYAT']:.2f} · " if it.get("T1_FIYAT") else ""
        mp_ek = f" · Pusula:{it['MAJOR_PUSULA']:.2f}" if it.get("MAJOR_PUSULA") else ""
        etiket = (
            f"[{it['SKOR']}/100 · {dur_k}] E34 {float(it.get('E34_UZAK_PCT', 0.0)):+.1f}% · "
            f"Alım:{it['ALIM_ALT']:.2f}-{it['ALIM_UST']:.2f} · "
            f"Stop:{it['STOP_FIYAT']:.2f} · {t1_ek}Hedef:{it['HEDEF_FIYAT']:.2f} ({it['RR']}R) · "
            f"D1:{d1_s} · R1:{r1_s}{mp_ek}{aile_ek}"
        )
        ilk10_k.append({
            "MUM": gs_i10_zaman,
            "SEMBOL": it["SEMBOL"],
            "STRATEJILER": [etiket],
            "FIYAT": round(float(it["FIYAT"]), 2),
            "RSI": it["RSI"],
        })

    # 2) DUSEN_KIRILIMI (en yuksek periyot oncelikli: HAFTALIK > GUNLUK > 4S > 1S)
    dk_map = {}
    for tf_ad in ("HAFTALIK", "GÜNLÜK", "4S", "1S"):
        for it in dk_results.get(tf_ad, []):
            s = str(it["Hisse"]).strip().upper()
            if s not in dk_map:
                dk_map[s] = {"MUM": it.get("İlk Tespit", tr_time), "SEMBOL": s, "STRATEJILER": [], "FIYAT": float(it["Fiyat"]), "RSI": rsi_haritasi.get(s, "")}
            dk_map[s]["STRATEJILER"].append(f"DÜŞEN ({tf_ad})")
    dusen_k = sorted(dk_map.values(), key=lambda x: (-len(x["STRATEJILER"]), x["SEMBOL"]))

    # 3) DIP_VE_EMA
    dip_k = []
    if ana_df is not None and not ana_df.empty:
        for _, r in ana_df.iterrows():
            s = str(r["SEMBOL"]).strip().upper()
            dip_k.append({
                "MUM": str(r["MUM ZAMANI"]).strip(),
                "SEMBOL": s,
                "STRATEJILER": [f"{r['STRATEJI']} ({r['SINYAL YASI']})"],
                "FIYAT": float(r["FIYAT"]),
                "RSI": round(float(r["RSI14"]), 2),
            })

    # 4) TD_SEQUENTIAL (Günlük & Haftalık)
    td_map = {}
    for r in td_sonuclar:
        s = str(r["Hisse"]).strip().upper()
        per = "1G" if r["Periyot"] == "Günlük" else "1H"
        etiket = f"TD {r['Sinyal']} ({per})"
        if s not in td_map:
            td_map[s] = {"MUM": r.get("İlk Tespit", tr_time), "SEMBOL": s, "STRATEJILER": [], "FIYAT": float(r["Son Fiyat"]), "RSI": rsi_haritasi.get(s, "")}
        if etiket not in td_map[s]["STRATEJILER"]:
            td_map[s]["STRATEJILER"].append(etiket)
    td_k = sorted(td_map.values(), key=lambda x: x["SEMBOL"])

    # 5) KARMA_TARAMA
    ek_k = []
    if ek_df is not None and not ek_df.empty:
        for _, r in ek_df.iterrows():
            s = str(r["SEMBOL"]).strip().upper()
            st_list = [x.strip() for x in str(r["STRATEJILER"]).split("+") if x.strip()]
            ek_k.append({
                "MUM": str(r["MUM ZAMANI"]).strip(),
                "SEMBOL": s,
                "STRATEJILER": st_list,
                "FIYAT": float(r["FIYAT"]),
                "RSI": round(float(r["RSI14"]), 2),
            })

    # 6) MALIBABA PRO (1G EMA34 -%0.5..+%3.5)
    mb_k = []
    if malibaba_df is not None and not malibaba_df.empty:
        for _, r in malibaba_df.iterrows():
            s = str(r["SEMBOL"]).strip().upper()
            onay_ek = f" · {r['DIGER ONAY']}" if str(r.get("DIGER ONAY", "")).strip() else ""
            st_mb = (
                f"[{int(r.get('SKOR', 0))}/100 {r.get('DERECE', '')}] {r.get('DURUM', '')} · "
                f"EMA34 {float(r.get('EMA34 FARK %', 0.0)):+.2f}% · {float(r.get('RR 60G', 0.0)):.1f}R{onay_ek}"
            )
            mb_k.append({
                "MUM": str(r["MUM ZAMANI"]).strip(),
                "SEMBOL": s,
                "STRATEJILER": [st_mb],
                "FIYAT": float(r["FIYAT"]),
                "RSI": round(float(r["RSI14"]), 1),
            })

    return {
        "FATHERPRO_ILK10": ilk10_k,
        "DUSEN_KIRILIMI": dusen_k,
        "DIP_VE_EMA": dip_k,
        "TD_SEQUENTIAL": td_k,
        "KARMA_TARAMA": ek_k,
        "MALIBABA": mb_k,
    }


def google_sheets_aktar(
    ana_df, ek_df, dk_results, td_sonuclar, ilk10_list, rsi_haritasi, tr_time, simdi_ist,
    son_islem_gunu=None, malibaba_df=None,
):
    creds_raw = os.environ.get("GOOGLE_CREDENTIALS_JSON", "").strip()
    if not creds_raw:
        print("[GSHEET] GOOGLE_CREDENTIALS_JSON tanimli degil, aktarim atlandi.")
        return

    # 3) Kayit penceresi disinda Google Sheets API'ye hic baglanip OZET_KARNE'yi sifirlama
    force_gs = os.environ.get("FORCE_GSHEET", "").strip().lower() in ("1", "true", "yes")
    if (not force_gs) and (not _gs_kayit_saati_mi(simdi_ist)):
        print(f"[GSHEET] Saat {tr_time} (kayit saati: yalnizca gun sonu 18:15-19:30). API cagrisi atlandi.")
        return
    if force_gs:
        print(f"[GSHEET] Manuel force_gsheet=true aktif — kayit penceresi disinda guncelleniyor ({tr_time}).")

    try:
        import gspread
        from google.oauth2.service_account import Credentials

        info = json.loads(creds_raw)
        scopes = [
            "https://www.googleapis.com/auth/spreadsheets",
            "https://www.googleapis.com/auth/drive",
        ]
        creds = Credentials.from_service_account_info(info, scopes=scopes)
        gc = gspread.authorize(creds)

        sheet_id_raw = os.environ.get("GOOGLE_SHEET_ID", "").strip()
        if sheet_id_raw:
            m = re.search(r"/d/([a-zA-Z0-9-_]+)", sheet_id_raw)
            sheet_id = m.group(1) if m else sheet_id_raw
            sh = _gs_retry(gc.open_by_key, sheet_id)
        else:
            sh = _gs_retry(gc.open, GSHEET_TABLO_ADI)

        sep = _gs_ayirac_bul(sh)
        ws_mevcut = {w.title: w for w in _gs_retry(sh.worksheets)}

        if "EK_4_STRATEJI" in ws_mevcut and "KARMA_TARAMA" not in ws_mevcut:
            try:
                ws_eski_ek = ws_mevcut.pop("EK_4_STRATEJI")
                ws_eski_ek.update_title("KARMA_TARAMA")
                ws_mevcut["KARMA_TARAMA"] = ws_eski_ek
            except Exception:
                pass

        # 6 aktif modern sekmeyi hazirla (eski TOP 5 / ORTAK_CIKANLAR sekmeleri gecmis arsiv olarak sagda korunur)
        ws_map = {}
        yeni_sekme_acildi = False
        for idx_s, (sekme_ad, banner, rgb) in enumerate(GSHEET_SEKMELER, start=1):
            yeni_acildi = sekme_ad not in ws_mevcut
            if yeni_acildi:
                ws = sh.add_worksheet(title=sekme_ad, rows=400, cols=len(GSHEET_SEKME_KOLONLARI))
                yeni_sekme_acildi = True
            else:
                ws = ws_mevcut[sekme_ad]
            ws_map[sekme_ad] = ws
            if yeni_acildi:
                _gs_modern_sekme_tasarla(sh, ws, banner, rgb, idx_s)

        # Yeni sekme acildiysa tum 6 aktif sekmenin sol-sag sirasini (1..6) senkronize et
        if yeni_sekme_acildi:
            sira_istekleri = [
                {
                    "updateSheetProperties": {
                        "properties": {"sheetId": ws_map[sekme_ad].id, "index": idx_s},
                        "fields": "index",
                    }
                }
                for idx_s, (sekme_ad, _, _) in enumerate(GSHEET_SEKMELER, start=1)
            ]
            sh.batch_update({"requests": sira_istekleri})

        grup_verileri = _gs_grup_kayitlarini_hazirla(
            ana_df, ek_df, dk_results, td_sonuclar, ilk10_list, rsi_haritasi, tr_time,
            son_islem_gunu=son_islem_gunu, malibaba_df=malibaba_df,
        )

        ozet_log = []
        for sekme_ad, _, _ in GSHEET_SEKMELER:
            yeni_n, gunc_n = _gs_sekmeye_yaz(
                ws_map[sekme_ad],
                grup_verileri[sekme_ad],
                sep,
                ustune_yaz=(sekme_ad in ("FATHERPRO_ILK10", "MALIBABA")),
            )
            ozet_log.append(f"{sekme_ad}:+{yeni_n}/{gunc_n}")

        # Özet karneyi veri sekmeleri basariyla yazildiktan SONRA guncelle
        _gs_ozet_karne_hazirla(sh, sep, tr_time)

        print(f"[GSHEET] Kapanis kaydi tamamlandi ({tr_time}) | {' | '.join(ozet_log)}")
    except Exception as e:
        print(f"[GSHEET] Aktarim hatasi (web paneli etkilenmedi): {e}")
        try:
            _tok = os.environ.get("TELEGRAM_BOT_TOKEN", "").strip()
            _cid_raw = os.environ.get("TELEGRAM_CHAT_ID", "").strip()
            if _tok and _cid_raw:
                _cid0 = [c.strip() for c in _cid_raw.split(",") if c.strip()][0]
                _hata_kisa = html.escape(str(e)[:220], quote=True)
                requests.post(
                    f"https://api.telegram.org/bot{_tok}/sendMessage",
                    json={
                        "chat_id": _cid0,
                        "text": f"⚠️ <b>[GSHEET HATA]</b> <i>({tr_time})</i>\nGoogle E-Tablolar kapanış kaydı başarısız oldu (web paneli etkilenmedi):\n<code>{_hata_kisa}</code>",
                        "parse_mode": "HTML",
                        "disable_web_page_preview": True,
                    },
                    timeout=12,
                )
        except Exception:
            pass


def _tg_html_temizle(txt: str) -> str:
    return html.escape(str(txt), quote=True)


def _tg_token_maskele(metin: str, token: str) -> str:
    s = str(metin)
    return s.replace(token, "***") if token else s


def _tg_mesajlari_parcala(satirlar: list, limit: int = 3800) -> list:
    """Telegram 4096 karakter sinirina takilmamak icin satirlari guvenli parcalara boler."""
    parcalar = []
    aktif = []
    uzunluk = 0
    for s in satirlar:
        ek = len(s) + 1
        if aktif and (uzunluk + ek > limit):
            parcalar.append("\n".join(aktif))
            aktif = [s]
            uzunluk = len(s)
        else:
            aktif.append(s)
            uzunluk += ek
    if aktif:
        parcalar.append("\n".join(aktif))
    return parcalar


def telegram_bildirim_gonder(
    ilk10_list: list,
    xu100_info: dict,
    breadth: dict,
    prev_tg_state: dict,
    new_tg_state: dict,
    tr_time: str,
    simdi_ist: datetime,
    son_islem_gunu=None,
    pusu_events: list = None,
    pusu_tetik_anahtarlar: list = None,
    level_events: list = None,
    takip_state_map: dict = None,
):
    """
    FATHERPRO İLK10 Telegram Bildirim Motoru (Sıfır Spam):
    1) FATHERPRO İLK10'a YENİ giren hisseler veya İZLEME -> ALIM HAZIR yükselen hisseler
    2) İLK10 Hedef / R1 Kırılımı / Stop uyarıları (Telegram-only, sitede yer kaplamaz)
    3) Pusu Tetiklemeleri (günlük kilitli)
    4) BIST100 Rejim Geçişi ve 14:20 / 18:27 kapanış özetleri
    """
    pusu_events = list(pusu_events or [])
    pusu_tetik_anahtarlar = list(pusu_tetik_anahtarlar or [])
    level_events = list(level_events or [])
    takip_state_map = takip_state_map if isinstance(takip_state_map, dict) else {}
    token = os.environ.get("TELEGRAM_BOT_TOKEN", "").strip()
    chat_raw = os.environ.get("TELEGRAM_CHAT_ID", "").strip()
    force_tg = os.environ.get("FORCE_TG", "").strip().lower() in ("1", "true", "yes")

    # Tatil / hafta sonu manuel test kosularinda tg_state kirletme ve Telegram'a spam atma (FORCE_TG=true haric)
    if _bist_tatil_mi(simdi_ist.date()) and not force_tg:
        new_tg_state.update(prev_tg_state)
        print(f"[TG] Tatil / hafta sonu kosusu ({tr_time}) — Telegram bildirimi atlandi, tg_state korundu.")
        return True

    bugun_str = son_islem_gunu.strftime("%d.%m.%Y") if son_islem_gunu is not None else simdi_ist.strftime("%d.%m.%Y")
    onceki_tg_tarih = prev_tg_state.get("TG_TARIH", {}).get("saat", "") if isinstance(prev_tg_state.get("TG_TARIH"), dict) else ""
    ayni_gun = (onceki_tg_tarih == bugun_str)

    # Ayni gunde tum TG_ILK10 kayitlari flip-flop korumasi icin sayilir;
    # yeni gunde ise yalnizca dun kapanista aktif kalmis (aktif=True) kayitlar korunur,
    # dun dusenler ertesi sabah 10:20'de taze girerse tekrar bildirilir.
    onceki_i10_map = {}
    hazir_bildirilen_bugun = set()
    for k, v in prev_tg_state.items():
        if k.startswith("TG_ILK10:") and isinstance(v, dict):
            sym_k = k.split(":", 1)[1]
            if ayni_gun or bool(v.get("aktif", False)):
                onceki_i10_map[sym_k] = str(v.get("durum", "IZLEME"))
            if ayni_gun and (v.get("hazir_gun") == bugun_str or str(v.get("durum", "")) == "HAZIR"):
                hazir_bildirilen_bugun.add(sym_k)

    yeni_i10 = []
    yukselen_sym = set()
    for it in ilk10_list:
        sym = it["SEMBOL"]
        dur = str(it.get("DURUM_KOD", "IZLEME"))
        if sym not in onceki_i10_map:
            yeni_i10.append(it)
        elif onceki_i10_map[sym] != "HAZIR" and dur == "HAZIR" and sym not in hazir_bildirilen_bugun:
            yeni_i10.append(it)
            yukselen_sym.add(sym)

    onceki_rejim = prev_tg_state.get("TG_REJIM", {}).get("saat", "") if isinstance(prev_tg_state.get("TG_REJIM"), dict) else ""
    simdiki_rejim = xu100_info.get("rejim_kod", "BEKLEMEDE")
    rejim_degisti = bool(onceki_rejim) and (onceki_rejim != simdiki_rejim)

    # Kapanis ozeti penceresi (BIST tatillerinde asla kapanis ozeti atmaz)
    ozet_etiket = ""
    if not _bist_tatil_mi(simdi_ist.date()):
        dk = simdi_ist.hour * 60 + simdi_ist.minute
        gun_str = simdi_ist.strftime("%d.%m.%Y")
        if _bist_yarim_gun_mu(simdi_ist.date()):
            if (12 * 60 + 45) <= dk <= (13 * 60 + 45):
                ozet_etiket = f"{gun_str}_12"
        else:
            if (14 * 60 + 16) <= dk <= (14 * 60 + 50):
                ozet_etiket = f"{gun_str}_14"
            elif (18 * 60 + 15) <= dk <= (19 * 60 + 30):
                ozet_etiket = f"{gun_str}_18"

    onceki_ozet = prev_tg_state.get("TG_OZET", {}).get("saat", "") if isinstance(prev_tg_state.get("TG_OZET"), dict) else ""
    kapanis_ozeti_gonder = bool(ozet_etiket) and (ozet_etiket != onceki_ozet)

    if not token or not chat_raw:
        new_tg_state.update(prev_tg_state)
        print("[TG] TELEGRAM_BOT_TOKEN / TELEGRAM_CHAT_ID tanimli degil, bildirim atlandi (tg_state korundu).")
        return True

    chat_hash = hashlib.sha256(chat_raw.encode("utf-8")).hexdigest()[:12]
    onceki_chat_hash = prev_tg_state.get("TG_CHATS", {}).get("saat", "") if isinstance(prev_tg_state.get("TG_CHATS"), dict) else ""
    yeni_kanal_ozet = chat_hash != onceki_chat_hash
    tam_ozet_modu = kapanis_ozeti_gonder or yeni_kanal_ozet

    # Gun ici flip-flop korumasi: ayni gun icinde bildirilen kayitlar aktif=False olarak gun sonuna kadar tutulur
    aday_tg_state = {}
    if ayni_gun:
        for k, v in prev_tg_state.items():
            if k.startswith("TG_ILK10:") and isinstance(v, dict):
                cp = dict(v)
                cp["aktif"] = False
                aday_tg_state[k] = cp
            elif k.startswith("TG_PUSU:") and isinstance(v, dict):
                aday_tg_state[k] = dict(v)
    for pk in pusu_tetik_anahtarlar:
        aday_tg_state[f"TG_PUSU:{pk}"] = {"saat": tr_time, "fiyat": 1.0}
    for tk_k, tk_v in takip_state_map.items():
        if str(tk_k).startswith("TG_TAKIP:") and isinstance(tk_v, dict):
            aday_tg_state[tk_k] = dict(tk_v)

    for it in ilk10_list:
        s = it["SEMBOL"]
        k = f"TG_ILK10:{s}"
        dur = str(it.get("DURUM_KOD", "IZLEME"))
        if s in onceki_i10_map and k in prev_tg_state and isinstance(prev_tg_state[k], dict):
            eski_v = dict(prev_tg_state[k])
            eski_v["durum"] = dur
            if dur == "HAZIR":
                eski_v["hazir_gun"] = bugun_str
            eski_v["aktif"] = True
            aday_tg_state[k] = eski_v
        else:
            rec_new = {"saat": tr_time, "fiyat": round(float(it["FIYAT"]), 2), "durum": dur, "aktif": True}
            if dur == "HAZIR":
                rec_new["hazir_gun"] = bugun_str
            aday_tg_state[k] = rec_new

    aday_tg_state["TG_REJIM"] = {"saat": simdiki_rejim, "fiyat": float(xu100_info.get("skor", 50))}
    aday_tg_state["TG_OZET"] = {"saat": ozet_etiket if kapanis_ozeti_gonder else onceki_ozet, "fiyat": 1.0}
    aday_tg_state["TG_CHATS"] = {"saat": chat_hash, "fiyat": 1.0}
    aday_tg_state["TG_TARIH"] = {"saat": bugun_str, "fiyat": 1.0}

    if not any([yeni_i10, tam_ozet_modu, rejim_degisti, pusu_events, level_events]):
        new_tg_state.update(aday_tg_state)
        print(f"[TG] Yeni FATHERPRO ILK10 sinyali/ozeti yok ({len(ilk10_list)} hisse zaten bildirildi).")
        return True

    def _tg_kisa_zaman(z_str: str) -> str:
        if not z_str:
            return ""
        if len(z_str) >= 16 and z_str[:10] != tr_time[:10]:
            return f"{z_str[:5]} {z_str[-5:]}"
        return z_str[-5:]

    xu_f = xu100_info.get("fiyat")
    xu_p = xu100_info.get("gunluk_yuzde")
    xu_satir = f"{xu_f:,.0f}".replace(",", ".") + (f" ({xu_p:+.2f}%)" if xu_p is not None else "") if xu_f else "—"
    b_e34 = round(breadth["ema34_ustu"] / breadth["ema34_n"] * 100.0) if breadth.get("ema34_n", 0) > 0 else 0

    if kapanis_ozeti_gonder:
        baslik = "🔔 <b>FATHERPRO İLK10 · GÜN ORTASI ÖZETİ</b>" if ozet_etiket.endswith("_14") else "🔔 <b>FATHERPRO İLK10 · KAPANIŞ ÖZETİ</b>"
    elif yeni_kanal_ozet:
        baslik = "📡 <b>FATHERPRO İLK10 · GÜNCEL ÖZET</b>"
    elif level_events and not yeni_i10:
        baslik = "📡 <b>FATHERPRO İLK10 · SEVİYE UYARISI</b>"
    elif pusu_events and not yeni_i10:
        baslik = "⚡ <b>FATHERPRO · PUSU TETİKLENDİ</b>"
    elif rejim_degisti and not yeni_i10:
        baslik = "⚡ <b>FATHERPRO · BIST100 REJİM GEÇİŞİ</b>"
    else:
        baslik = "🚨 <b>FATHERPRO İLK10 · YENİ SİNYAL</b>"

    satirlar = [
        f"{baslik}  <i>({tr_time})</i>",
        f"🏛️ <b>BIST100:</b> {xu_satir} · {_tg_html_temizle(xu100_info['rejim'])} (<b>{xu100_info['skor']}/100</b>) · EMA34 Üstü: %{b_e34}",
    ]
    if rejim_degisti:
        satirlar.append(f"⚡ <b>Rejim Geçişi:</b> {_tg_html_temizle(onceki_rejim)} → <b>{_tg_html_temizle(simdiki_rejim)}</b>")
    if level_events:
        satirlar.append("\n━━━ <b>📡 İLK10 SEVİYE TAKİBİ</b> ━━━")
        for lev in level_events[:8]:
            satirlar.append(str(lev))
    if pusu_events:
        satirlar.append("\n━━━ <b>⚡ PUSU TETİKLERİ</b> ━━━")
        for pev in pusu_events[:5]:
            satirlar.append(str(pev))

    goster_i10 = ilk10_list if (tam_ozet_modu or rejim_degisti) else yeni_i10
    if goster_i10 or tam_ozet_modu or rejim_degisti:
        h_say = sum(1 for x in goster_i10 if x.get("DURUM_KOD") == "HAZIR")
        iz_say = len(goster_i10) - h_say
        bolum_ad = (
            f"FATHERPRO İLK10 ({len(goster_i10)} · {h_say} Hazır / {iz_say} İzleme)"
            if (tam_ozet_modu or rejim_degisti)
            else f"YENİ FATHERPRO İLK10 ({len(goster_i10)})"
        )
        satirlar.append(f"\n━━━ <b>🧠 {bolum_ad}</b> ━━━")
    if goster_i10:
        sira_map = {x["SEMBOL"]: i for i, x in enumerate(ilk10_list, start=1)}
        for it in goster_i10:
            sym = it["SEMBOL"]
            sira_no = sira_map.get(sym, 0)
            sr = it.get("SR", {})
            d1_txt = f"{sr['d1']['fiyat']:.2f}" if sr.get("d1") else "—"
            r1_txt = f"{sr['r1']['fiyat']:.2f}" if sr.get("r1") else "—"
            tv_url = f"https://tr.tradingview.com/chart/?symbol=BIST:{sym}&interval=D"
            gp_v = it.get("GUNLUK_PCT")
            fk_txt = f" (Gün: {float(gp_v):+.2f}%)" if (isinstance(gp_v, (int, float)) and np.isfinite(gp_v)) else ""
            hazir_mi = it.get("DURUM_KOD") == "HAZIR"
            dur_lbl = "🟢 <b>ALIM HAZIR</b>" if hazir_mi else "🟡 <b>İZLEME</b>"
            if sym in yukselen_sym:
                dur_lbl += " ⬆️"
            aile_str = _tg_html_temizle(it.get("AILE_STR", ""))
            v_not = _tg_html_temizle(str(it.get("VETO_NOT", "")).strip())
            v_satir = f"\nℹ️ {v_not}" if (not hazir_mi and v_not) else ""
            sym_esc = _tg_html_temizle(sym)
            giris_esc = _tg_html_temizle(it["GIRIS_DURUM"])
            t1_tg = f"T1: {it['T1_FIYAT']:.2f} → " if it.get("T1_FIYAT") else ""
            uy_list = it.get("UYARILAR") or []
            uy_satir = f"\n⚠️ {_tg_html_temizle(uy_list[0])}" if uy_list else ""
            satirlar.append(
                f"<b>#{sira_no} <a href=\"{tv_url}\">{sym_esc}</a></b> · {dur_lbl} · <b>{it['SKOR']}/100</b> (E34 {float(it.get('E34_UZAK_PCT', 0.0)):+.1f}%)\n"
                f"💰 İlk Sinyal ({_tg_kisa_zaman(it['MUM'])}): {it['TARAMA_FIYATI']:.2f} ₺ · Güncel: <b>{it['FIYAT']:.2f} ₺</b>{fk_txt}\n"
                f"🎯 Alım: <b>{it['ALIM_ALT']:.2f}–{it['ALIM_UST']:.2f} ₺</b> ({giris_esc}) · 🧩 {aile_str}\n"
                f"🛡️ Stop: {it['STOP_FIYAT']:.2f} ({it['STOP_YUZDE']:.1f}%) → {t1_tg}Hedef: {it['HEDEF_FIYAT']:.2f} ({it['HEDEF_YUZDE']:+.1f}% · {it['RR']}R)\n"
                f"📐 D1: {d1_txt} · R1: {r1_txt} · RS: {it['RS_FARK']:+.1f}% · Hacim: {it['HACIM_X']:.1f}x{v_satir}{uy_satir}"
            )
    elif tam_ozet_modu or rejim_degisti:
        satirlar.append("🛡️ Şu an FATHERPRO İLK10 kriterini geçen aday bulunmuyor.")

    satirlar.append('\n🌐 <a href="https://shervum.github.io/bist-tarama/#ilk10">FATHERPRO İLK10 Canlı Paneli Aç ↗</a>')
    mesaj_parcalari = _tg_mesajlari_parcala(satirlar, limit=3800)

    chat_ids = [c.strip() for c in chat_raw.split(",") if c.strip()]
    gonderilen = 0
    for cid in chat_ids:
        cid_ok = True
        for parca in mesaj_parcalari:
            parca_ok = False
            for deneme in range(2):
                try:
                    resp = requests.post(
                        f"https://api.telegram.org/bot{token}/sendMessage",
                        json={
                            "chat_id": cid,
                            "text": parca,
                            "parse_mode": "HTML",
                            "disable_web_page_preview": True,
                        },
                        timeout=15,
                    )
                    if resp.status_code == 200:
                        parca_ok = True
                        break
                    if resp.status_code == 429 and deneme == 0:
                        try:
                            bekle_s = float(resp.json().get("parameters", {}).get("retry_after", 2.0))
                        except Exception:
                            bekle_s = 2.0
                        time.sleep(min(max(bekle_s, 1.0), 15.0))
                        continue
                    if resp.status_code in (500, 502, 503, 504) and deneme == 0:
                        time.sleep(2.0)
                        continue
                    print(f"[TG] Mesaj hatasi (chat {cid}): {resp.status_code} {_tg_token_maskele(resp.text[:160], token)}")
                    break
                except Exception as e:
                    if deneme == 0:
                        time.sleep(1.5)
                        continue
                    print(f"[TG] Baglanti hatasi (chat {cid}): {_tg_token_maskele(e, token)}")
            if not parca_ok:
                cid_ok = False
        if cid_ok:
            gonderilen += 1

    # Yalnizca en az bir hedefe basarili teslim olduysa tg_state'i guncelle; tumu hata verdiyse onceki state korunur
    if gonderilen > 0:
        new_tg_state.update(aday_tg_state)
    else:
        new_tg_state.update(prev_tg_state)
        print("[TG] UYARI: Mesaj teslim edilemedi, tg_state onceki halinde korundu (sonraki taramada tekrar denenecek).")

    print(
        f"[TG] Bildirim tamamlandi | Gonderilen: {gonderilen}/{len(chat_ids)} ({len(mesaj_parcalari)} parca) | "
        f"Yeni/Yukselen ILK10: {len(yeni_i10)} (Hazira Yukselen: {len(yukselen_sym)}) | Kapanis Ozeti: {kapanis_ozeti_gonder}"
    )
    return gonderilen > 0


if __name__ == "__main__":
    main()
