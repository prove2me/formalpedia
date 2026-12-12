-- Prove2me | Theorems.hex_55.hex_a9.Thm_NonTracialAsymmetricBsm_thm06_heatbath_lower_bound_and_half_threshold
-- name    : NonTracialAsymmetricBsm.thm06_heatbath_lower_bound_and_half_threshold
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:16:09.021074+00:00
-- url     : https://prove2.me/theorems/55a9927a-7c6a-5e0c-b461-99d18043a958
-- title:
--   Thm06 heatbath lower bound and half threshold: Theorem 6 (Universal Strict Lower Bound > -1/2 and Positivity when pi_max <= 1/2):
-- statement:
--   Theorem 6 (Universal Strict Lower Bound > -1/2 and Positivity when pi_max <= 1/2):
--       For any positive denominator D_S > 0, pi_max = p/D < 1 (p < D):
--         (1) 1/2 - p/D + 2/D_S > -1/2  (since D - p > 0 and 2/D_S > 0);
--         (2) if 2*p <= D (i.e. pi_max <= 1/2), then 1/2 - p/D + 2/D_S > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonTracialAsymmetricBsm.thm06_heatbath_lower_bound_and_half_threshold` from `lean/NonTracialAsymmetricQuantumBsm.lean` (`ARR-2026-6FWGPKZRVA9DF9PZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Asymmetric Non-Tracial Quantum Bochner-Sherman-Morrison Master Equation: Dephasing-Removal Collapse on Complete Thermal Graphs, Secularization-Induced Sign ", AIRR.SCIENCE record ARR-2026-6FWGPKZRVA9DF9PZ, https://airr.science/papers/ARR-2026-6FWGPKZRVA9DF9PZ/ — lean/NonTracialAsymmetricQuantumBsm.lean#L135-L148

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem NonTracialAsymmetricBsm.thm06_heatbath_lower_bound_and_half_threshold (D p DS : Int)
    (hD : 0 < D) (hp : p < D) (hDS : 0 < DS) :
    0 < (D - p) * DS + 2 * D ∧
    (2 * p ≤ D → 0 < (D - 2 * p) * DS + 4 * D) := by sorry
