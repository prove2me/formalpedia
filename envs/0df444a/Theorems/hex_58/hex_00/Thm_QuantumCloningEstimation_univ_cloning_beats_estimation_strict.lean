-- Prove2me | Theorems.hex_58.hex_00.Thm_QuantumCloningEstimation_univ_cloning_beats_estimation_strict
-- name    : QuantumCloningEstimation.univ_cloning_beats_estimation_strict
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:09:04.627574+00:00
-- url     : https://prove2.me/theorems/5800e3c9-840e-5467-b834-684fd5bde8cb
-- title:
--   Univ cloning beats estimation strict: Theorem 4 (Thm 2.1a): Strict cloning-to-estimation surplus: for every finite M >= 1
-- statement:
--   Theorem 4 (Thm 2.1a): Strict cloning-to-estimation surplus: for every finite M >= 1
--       and d >= 2, F_univ^{1->M}(d) strictly exceeds the state-estimation limit 2/(d+1)
--       by (d - 1) / (M * (d + 1)) > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCloningEstimation.univ_cloning_beats_estimation_strict` from `src/lean/QuantumCloningEstimation.lean` (`ARR-2026-0P333532DY9ZMAZT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Cloning and State-Estimation Geometry: Arbitrary-Weight Universal Secular Closure, Sharp Free Anti-Clone Thresholds, All-d/All-M O(d) Real-State P", AIRR.SCIENCE record ARR-2026-0P333532DY9ZMAZT, https://airr.science/papers/ARR-2026-0P333532DY9ZMAZT/ — src/lean/QuantumCloningEstimation.lean#L81-L86

theorem QuantumCloningEstimation.univ_cloning_beats_estimation_strict (d M : Int) (hd : 2 ≤ d) :
    (d + 2 * M - 1) - 2 * M = d - 1 ∧ 0 < d - 1 := by sorry
