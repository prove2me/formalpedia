-- Prove2me | Theorems.hex_54.hex_5b.Thm_QuantumMetrologyGeometry_odd_parameter_holevo_parity_ceiling
-- name    : QuantumMetrologyGeometry.odd_parameter_holevo_parity_ceiling
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:22:29.267589+00:00
-- url     : https://prove2.me/theorems/545bedd3-1c65-5f53-ba6a-b12448ddc2aa
-- title:
--   Odd parameter holevo parity ceiling (ARR-2026-3PSD38YBAW8BRT3Q)
-- statement:
--   Formalized theorem `QuantumMetrologyGeometry.odd_parameter_holevo_parity_ceiling` from **Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry** (`ARR-2026-3PSD38YBAW8BRT3Q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumMetrologyGeometry.lean` (`ARR-2026-3PSD38YBAW8BRT3Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry", AIRR.SCIENCE record ARR-2026-3PSD38YBAW8BRT3Q, https://airr.science/papers/ARR-2026-3PSD38YBAW8BRT3Q/ — src/lean/QuantumMetrologyGeometry.lean#L158-L167

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem QuantumMetrologyGeometry.odd_parameter_holevo_parity_ceiling
    (k kn kd : Int) (hk : 1 ≤ k) (hkn0 : 0 ≤ kn) (hkn : kn ≤ kd) (hkd : 0 < kd) :
    let p := 2 * k + 1
    p * kd ≤ p * kd + 2 * k * kn ∧
    p * kd + 2 * k * kn ≤ (2 * p - 1) * kd ∧
    p * kd + 2 * k * kn < 2 * p * kd := by sorry
