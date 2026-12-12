-- Prove2me | Theorems.hex_ba.hex_2c.Thm_RleRelaxationV3_int_sum3_helper
-- name    : RleRelaxationV3.int_sum3_helper
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:54:15.791308+00:00
-- url     : https://prove2.me/theorems/ba2cdc5b-224f-5152-9629-ce33fe393b1b
-- title:
--   Int sum3 helper (ARR-2026-3RH54K4NC58MRSX3)
-- statement:
--   Formalized theorem `RleRelaxationV3.int_sum3_helper` from **Exact Relaxation Optima, Global Two-Parameter Torus Bounds, Simplex Reweighting to 25/34, and Rational Clarke Stationarity on U(6)^3 for Four-Basis Quantum Measurement Channels** (`ARR-2026-3RH54K4NC58MRSX3`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/RleRelaxationV3.lean` (`ARR-2026-3RH54K4NC58MRSX3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Relaxation Optima, Global Two-Parameter Torus Bounds, Simplex Reweighting to 25/34, and Rational Clarke Stationarity on U(6)^3 for Four-Basis Quantum Meas", AIRR.SCIENCE record ARR-2026-3RH54K4NC58MRSX3, https://airr.science/papers/ARR-2026-3RH54K4NC58MRSX3/ (DOI: 10.5281/zenodo.24659616) — src/lean/RleRelaxationV3.lean#L779-L781

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem RleRelaxationV3.int_sum3_helper (n1 d1 n2 d2 n3 d3 : Int)
    (h : ((n1 * d2 + n2 * d1) * d3 + n3 * (d1 * d2)) * 34 = 25 * (d1 * d2 * d3)) :
    34 * (n1 * d2 * d3 + n2 * d1 * d3 + n3 * d1 * d2) = 25 * (d1 * d2 * d3) := by sorry
