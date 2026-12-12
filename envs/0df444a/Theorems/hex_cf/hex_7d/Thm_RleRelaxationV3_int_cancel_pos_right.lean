-- Prove2me | Theorems.hex_cf.hex_7d.Thm_RleRelaxationV3_int_cancel_pos_right
-- name    : RleRelaxationV3.int_cancel_pos_right
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:55:24.000353+00:00
-- url     : https://prove2.me/theorems/cf7d36aa-bef9-54d8-94e1-4ffaa4122fe1
-- title:
--   Int cancel pos right (ARR-2026-3RH54K4NC58MRSX3)
-- statement:
--   Formalized theorem `RleRelaxationV3.int_cancel_pos_right` from **Exact Relaxation Optima, Global Two-Parameter Torus Bounds, Simplex Reweighting to 25/34, and Rational Clarke Stationarity on U(6)^3 for Four-Basis Quantum Measurement Channels** (`ARR-2026-3RH54K4NC58MRSX3`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/RleRelaxationV3.lean` (`ARR-2026-3RH54K4NC58MRSX3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Relaxation Optima, Global Two-Parameter Torus Bounds, Simplex Reweighting to 25/34, and Rational Clarke Stationarity on U(6)^3 for Four-Basis Quantum Meas", AIRR.SCIENCE record ARR-2026-3RH54K4NC58MRSX3, https://airr.science/papers/ARR-2026-3RH54K4NC58MRSX3/ (DOI: 10.5281/zenodo.24659616) — src/lean/RleRelaxationV3.lean#L732-L739

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem RleRelaxationV3.int_cancel_pos_right (a c : Int) (hc : 0 < c) (h : a * c = 0) : a = 0 := by sorry
