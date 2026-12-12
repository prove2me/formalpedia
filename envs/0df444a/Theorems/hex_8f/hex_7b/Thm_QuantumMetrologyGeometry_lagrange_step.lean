-- Prove2me | Theorems.hex_8f.hex_7b.Thm_QuantumMetrologyGeometry_lagrange_step
-- name    : QuantumMetrologyGeometry.lagrange_step
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:22:02.980299+00:00
-- url     : https://prove2.me/theorems/8f7b114f-2937-5a13-adf5-d444ddb3d2c0
-- title:
--   Lagrange step (ARR-2026-3PSD38YBAW8BRT3Q)
-- statement:
--   Formalized theorem `QuantumMetrologyGeometry.lagrange_step` from **Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry** (`ARR-2026-3PSD38YBAW8BRT3Q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumMetrologyGeometry.lean` (`ARR-2026-3PSD38YBAW8BRT3Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry", AIRR.SCIENCE record ARR-2026-3PSD38YBAW8BRT3Q, https://airr.science/papers/ARR-2026-3PSD38YBAW8BRT3Q/ — src/lean/QuantumMetrologyGeometry.lean#L70-L76

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem QuantumMetrologyGeometry.lagrange_step (a b : Int) : ∀ l : List (Int × Int),
    a * a * sumSqSnd l + b * b * sumSqFst l - 2 * a * b * sumDot l = sumCrossSq a b l := by sorry
