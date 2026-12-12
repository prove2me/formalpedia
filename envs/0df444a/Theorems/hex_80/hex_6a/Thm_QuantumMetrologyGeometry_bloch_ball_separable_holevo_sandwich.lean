-- Prove2me | Theorems.hex_80.hex_6a.Thm_QuantumMetrologyGeometry_bloch_ball_separable_holevo_sandwich
-- name    : QuantumMetrologyGeometry.bloch_ball_separable_holevo_sandwich
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:22:52.222189+00:00
-- url     : https://prove2.me/theorems/806a9fe3-3ea9-57eb-ae14-40fc71f937ed
-- title:
--   Bloch ball separable holevo sandwich (ARR-2026-3PSD38YBAW8BRT3Q)
-- statement:
--   Formalized theorem `QuantumMetrologyGeometry.bloch_ball_separable_holevo_sandwich` from **Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry** (`ARR-2026-3PSD38YBAW8BRT3Q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumMetrologyGeometry.lean` (`ARR-2026-3PSD38YBAW8BRT3Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry", AIRR.SCIENCE record ARR-2026-3PSD38YBAW8BRT3Q, https://airr.science/papers/ARR-2026-3PSD38YBAW8BRT3Q/ — src/lean/QuantumMetrologyGeometry.lean#L254-L256

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem QuantumMetrologyGeometry.bloch_ball_separable_holevo_sandwich (a b : Int) (ha : 0 < a) (hab : a < b) :
    9 * (3 * b + 2 * a) < 5 * (9 * b) ∧ 9 * b < 3 * (3 * b + 2 * a) := by sorry
