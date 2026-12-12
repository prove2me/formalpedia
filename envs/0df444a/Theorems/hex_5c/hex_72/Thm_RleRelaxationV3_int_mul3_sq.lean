-- Prove2me | Theorems.hex_5c.hex_72.Thm_RleRelaxationV3_int_mul3_sq
-- name    : RleRelaxationV3.int_mul3_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:53:44.000304+00:00
-- url     : https://prove2.me/theorems/5c723301-b656-556e-b804-54869fd0adee
-- title:
--   Int mul3 sq (ARR-2026-3RH54K4NC58MRSX3)
-- statement:
--   Formalized theorem `RleRelaxationV3.int_mul3_sq` from **Exact Relaxation Optima, Global Two-Parameter Torus Bounds, Simplex Reweighting to 25/34, and Rational Clarke Stationarity on U(6)^3 for Four-Basis Quantum Measurement Channels** (`ARR-2026-3RH54K4NC58MRSX3`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/RleRelaxationV3.lean` (`ARR-2026-3RH54K4NC58MRSX3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Relaxation Optima, Global Two-Parameter Torus Bounds, Simplex Reweighting to 25/34, and Rational Clarke Stationarity on U(6)^3 for Four-Basis Quantum Meas", AIRR.SCIENCE record ARR-2026-3RH54K4NC58MRSX3, https://airr.science/papers/ARR-2026-3RH54K4NC58MRSX3/ (DOI: 10.5281/zenodo.24659616) — src/lean/RleRelaxationV3.lean#L764-L765

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem RleRelaxationV3.int_mul3_sq (a b c : Int) :
    (a * b * c) * (a * b * c) = a * a * (b * b) * (c * c) := by sorry
