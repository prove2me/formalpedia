-- Prove2me | Theorems.hex_87.hex_de.Thm_QuantumMetrologyGeometry_intAbs_mul_nonneg_left
-- name    : QuantumMetrologyGeometry.intAbs_mul_nonneg_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:21:51.017988+00:00
-- url     : https://prove2.me/theorems/87de98a7-f4c2-5837-beec-5d94f9685436
-- title:
--   Int Abs mul nonneg left (ARR-2026-3PSD38YBAW8BRT3Q)
-- statement:
--   Formalized theorem `QuantumMetrologyGeometry.intAbs_mul_nonneg_left` from **Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry** (`ARR-2026-3PSD38YBAW8BRT3Q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumMetrologyGeometry.lean` (`ARR-2026-3PSD38YBAW8BRT3Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry", AIRR.SCIENCE record ARR-2026-3PSD38YBAW8BRT3Q, https://airr.science/papers/ARR-2026-3PSD38YBAW8BRT3Q/ — src/lean/QuantumMetrologyGeometry.lean#L28-L44

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem QuantumMetrologyGeometry.intAbs_mul_nonneg_left {w x : Int} (hw : 0 ≤ w) :
    intAbs (w * x) = w * intAbs x := by sorry
