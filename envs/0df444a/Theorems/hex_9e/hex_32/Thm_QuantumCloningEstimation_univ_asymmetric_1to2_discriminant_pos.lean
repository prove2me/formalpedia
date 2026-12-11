-- Prove2me | Theorems.hex_9e.hex_32.Thm_QuantumCloningEstimation_univ_asymmetric_1to2_discriminant_pos
-- name    : QuantumCloningEstimation.univ_asymmetric_1to2_discriminant_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:10:34.795087+00:00
-- url     : https://prove2.me/theorems/9e32591a-b238-5ddf-b869-78ff6bd62f45
-- title:
--   Univ asymmetric 1to2 discriminant pos: Theorem 2 (Thm 2.1a): Exact 1->2 asymmetric universal cloning quadratic discriminant
-- statement:
--   Theorem 2 (Thm 2.1a): Exact 1->2 asymmetric universal cloning quadratic discriminant
--       is strictly positive and strictly below (w1 + w2)^2 * d^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCloningEstimation.univ_asymmetric_1to2_discriminant_pos` from `src/lean/QuantumCloningEstimation.lean` (`ARR-2026-0P333532DY9ZMAZT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Cloning and State-Estimation Geometry: Arbitrary-Weight Universal Secular Closure, Sharp Free Anti-Clone Thresholds, All-d/All-M O(d) Real-State P", AIRR.SCIENCE record ARR-2026-0P333532DY9ZMAZT, https://airr.science/papers/ARR-2026-0P333532DY9ZMAZT/ — src/lean/QuantumCloningEstimation.lean#L48-L65

theorem QuantumCloningEstimation.univ_asymmetric_1to2_discriminant_pos (d w1 w2 : Int)
    (hd : 2 ≤ d) (hw1 : 0 < w1) (hw2 : 0 < w2) :
    0 < (w1 - w2) * (w1 - w2) * (d * d) + 4 * w1 * w2 ∧
    (w1 - w2) * (w1 - w2) * (d * d) + 4 * w1 * w2 < (w1 + w2) * (w1 + w2) * (d * d) := by sorry
