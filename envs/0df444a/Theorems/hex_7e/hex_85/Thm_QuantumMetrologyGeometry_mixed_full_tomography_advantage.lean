-- Prove2me | Theorems.hex_7e.hex_85.Thm_QuantumMetrologyGeometry_mixed_full_tomography_advantage
-- name    : QuantumMetrologyGeometry.mixed_full_tomography_advantage
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:22:34.875314+00:00
-- url     : https://prove2.me/theorems/7e85036e-ae49-5bdd-8232-fa263bb1d0f5
-- title:
--   Mixed full tomography advantage (ARR-2026-3PSD38YBAW8BRT3Q)
-- statement:
--   Formalized theorem `QuantumMetrologyGeometry.mixed_full_tomography_advantage` from **Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry** (`ARR-2026-3PSD38YBAW8BRT3Q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumMetrologyGeometry.lean` (`ARR-2026-3PSD38YBAW8BRT3Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry", AIRR.SCIENCE record ARR-2026-3PSD38YBAW8BRT3Q, https://airr.science/papers/ARR-2026-3PSD38YBAW8BRT3Q/ — src/lean/QuantumMetrologyGeometry.lean#L242-L246

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem QuantumMetrologyGeometry.mixed_full_tomography_advantage (d : Int) :
    let p := d * d - 1
    p * p = (d - 1) * ((d + 1) * p) := by sorry
