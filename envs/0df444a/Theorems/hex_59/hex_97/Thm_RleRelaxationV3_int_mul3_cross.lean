-- Prove2me | Theorems.hex_59.hex_97.Thm_RleRelaxationV3_int_mul3_cross
-- name    : RleRelaxationV3.int_mul3_cross
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:53:50.057786+00:00
-- url     : https://prove2.me/theorems/59979244-833c-5767-bc95-c6adc4e8c64f
-- title:
--   Int mul3 cross (ARR-2026-3RH54K4NC58MRSX3)
-- statement:
--   Formalized theorem `RleRelaxationV3.int_mul3_cross` from **Exact Relaxation Optima, Global Two-Parameter Torus Bounds, Simplex Reweighting to 25/34, and Rational Clarke Stationarity on U(6)^3 for Four-Basis Quantum Measurement Channels** (`ARR-2026-3RH54K4NC58MRSX3`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/RleRelaxationV3.lean` (`ARR-2026-3RH54K4NC58MRSX3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Relaxation Optima, Global Two-Parameter Torus Bounds, Simplex Reweighting to 25/34, and Rational Clarke Stationarity on U(6)^3 for Four-Basis Quantum Meas", AIRR.SCIENCE record ARR-2026-3RH54K4NC58MRSX3, https://airr.science/papers/ARR-2026-3RH54K4NC58MRSX3/ (DOI: 10.5281/zenodo.24659616) — src/lean/RleRelaxationV3.lean#L767-L768

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem RleRelaxationV3.int_mul3_cross (a1 a2 b1 b2 c : Int) :
    (a1 * b2 * c) * (a2 * b1 * c) = a1 * a2 * b1 * b2 * (c * c) := by sorry
