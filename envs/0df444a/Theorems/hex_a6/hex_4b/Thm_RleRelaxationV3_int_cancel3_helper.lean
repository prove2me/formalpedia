-- Prove2me | Theorems.hex_a6.hex_4b.Thm_RleRelaxationV3_int_cancel3_helper
-- name    : RleRelaxationV3.int_cancel3_helper
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:54:08.243389+00:00
-- url     : https://prove2.me/theorems/a64bea7b-201d-5b5a-92d7-27f893f00ff3
-- title:
--   Int cancel3 helper (ARR-2026-3RH54K4NC58MRSX3)
-- statement:
--   Formalized theorem `RleRelaxationV3.int_cancel3_helper` from **Exact Relaxation Optima, Global Two-Parameter Torus Bounds, Simplex Reweighting to 25/34, and Rational Clarke Stationarity on U(6)^3 for Four-Basis Quantum Measurement Channels** (`ARR-2026-3RH54K4NC58MRSX3`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/RleRelaxationV3.lean` (`ARR-2026-3RH54K4NC58MRSX3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Relaxation Optima, Global Two-Parameter Torus Bounds, Simplex Reweighting to 25/34, and Rational Clarke Stationarity on U(6)^3 for Four-Basis Quantum Meas", AIRR.SCIENCE record ARR-2026-3RH54K4NC58MRSX3, https://airr.science/papers/ARR-2026-3RH54K4NC58MRSX3/ (DOI: 10.5281/zenodo.24659616) — src/lean/RleRelaxationV3.lean#L776-L777

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem RleRelaxationV3.int_cancel3_helper (n d b c : Int) (h : 102 * (n * b * c) = 25 * (d * b * c)) :
    (102 * n - 25 * d) * (b * c) = 0 := by sorry
