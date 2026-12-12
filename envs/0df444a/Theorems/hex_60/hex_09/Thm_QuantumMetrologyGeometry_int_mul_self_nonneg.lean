-- Prove2me | Theorems.hex_60.hex_09.Thm_QuantumMetrologyGeometry_int_mul_self_nonneg
-- name    : QuantumMetrologyGeometry.int_mul_self_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:21:18.084809+00:00
-- url     : https://prove2.me/theorems/60093f8b-0284-5ba9-8a29-0dfd7c22e031
-- title:
--   Int mul self nonneg (ARR-2026-3PSD38YBAW8BRT3Q)
-- statement:
--   Formalized theorem `QuantumMetrologyGeometry.int_mul_self_nonneg` from **Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry** (`ARR-2026-3PSD38YBAW8BRT3Q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumMetrologyGeometry.lean` (`ARR-2026-3PSD38YBAW8BRT3Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry", AIRR.SCIENCE record ARR-2026-3PSD38YBAW8BRT3Q, https://airr.science/papers/ARR-2026-3PSD38YBAW8BRT3Q/ — src/lean/QuantumMetrologyGeometry.lean#L9-L15

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem QuantumMetrologyGeometry.int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by sorry
