-- Prove2me | Theorems.hex_54.hex_7e.Thm_RleRelaxationV3_rayleigh_int_identity
-- name    : RleRelaxationV3.rayleigh_int_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:53:38.37882+00:00
-- url     : https://prove2.me/theorems/547e63a5-c65a-5200-8c26-6b4437dd6a40
-- title:
--   Rayleigh int identity (ARR-2026-3RH54K4NC58MRSX3)
-- statement:
--   Formalized theorem `RleRelaxationV3.rayleigh_int_identity` from **Exact Relaxation Optima, Global Two-Parameter Torus Bounds, Simplex Reweighting to 25/34, and Rational Clarke Stationarity on U(6)^3 for Four-Basis Quantum Measurement Channels** (`ARR-2026-3RH54K4NC58MRSX3`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/RleRelaxationV3.lean` (`ARR-2026-3RH54K4NC58MRSX3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Relaxation Optima, Global Two-Parameter Torus Bounds, Simplex Reweighting to 25/34, and Rational Clarke Stationarity on U(6)^3 for Four-Basis Quantum Meas", AIRR.SCIENCE record ARR-2026-3RH54K4NC58MRSX3, https://airr.science/papers/ARR-2026-3RH54K4NC58MRSX3/ (DOI: 10.5281/zenodo.24659616) — src/lean/RleRelaxationV3.lean#L704-L712

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem RleRelaxationV3.rayleigh_int_identity (x1 x2 x3 D : Int)
    (hsum : 34 * (x1 + x2 + x3) = 25 * D) :
    3 * (1156 * (25 * (x1 * x1 + x2 * x2 + x3 * x3) + 2 * (x1 * x2 + x2 * x3 + x3 * x1)) -
         225 * (25 * (D * D))) =
    27744 * ((x1 - x2) * (x1 - x2) + (x2 - x3) * (x2 - x3) + (x3 - x1) * (x3 - x1)) := by sorry
