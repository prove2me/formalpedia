-- Prove2me | Theorems.hex_ad.hex_fe.Thm_LinearSwapRegretCore_sq_nonneg
-- name    : LinearSwapRegretCore.sq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T06:53:04.311318+00:00
-- url     : https://prove2.me/theorems/adfe947e-6eaa-5f3b-a9f9-22b03f6e263c
-- title:
--   Sq nonneg (ARR-2026-5G4EGTRH2N9FGTXD)
-- statement:
--   Formalized theorem `LinearSwapRegretCore.sq_nonneg` from **Machine-Checked Exact-Rational Adjugate Perron, Treeplex Stability, and UTC Separation Certificates for Sub-Sqrt(T) Linear Swap Regret in Polyhedral Games** (`ARR-2026-5G4EGTRH2N9FGTXD`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/LinearSwapRegretCore.lean` (`ARR-2026-5G4EGTRH2N9FGTXD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Adjugate Perron, Treeplex Stability, and UTC Separation Certificates for Sub-Sqrt(T) Linear Swap Regret in Polyhedral Games", AIRR.SCIENCE record ARR-2026-5G4EGTRH2N9FGTXD, https://airr.science/papers/ARR-2026-5G4EGTRH2N9FGTXD/ (DOI: 10.5281/zenodo.24646550) â€” lean/LinearSwapRegretCore.lean#L37-L43

import Definitions.hex_71.hex_53.Def_LinearSwapRegretCore_9FGTXD

open LinearSwapRegretCore

theorem LinearSwapRegretCore.sq_nonneg (z : Int) : 0 ≤ z * z := by sorry
