-- Prove2me | Theorems.hex_b9.hex_f6.Thm_QuantumCloningEstimation_real_vs_univ_estimation_gap_peak_d3_d4
-- name    : QuantumCloningEstimation.real_vs_univ_estimation_gap_peak_d3_d4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:09:29.233341+00:00
-- url     : https://prove2.me/theorems/b9f68f5e-4aec-5b74-9d31-e63c1b11f9ce
-- title:
--   Real vs univ estimation gap peak d3 d4: Theorem 11 (Cor 3.1): Exact 1-copy real-vs-universal state-estimation gap
-- statement:
--   Theorem 11 (Cor 3.1): Exact 1-copy real-vs-universal state-estimation gap
--       3/(d+2) - 2/(d+1) = (d - 1)/((d+1)*(d+2)) peaks uniquely at d in {3, 4} with value 1/10.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCloningEstimation.real_vs_univ_estimation_gap_peak_d3_d4` from `src/lean/QuantumCloningEstimation.lean` (`ARR-2026-0P333532DY9ZMAZT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Cloning and State-Estimation Geometry: Arbitrary-Weight Universal Secular Closure, Sharp Free Anti-Clone Thresholds, All-d/All-M O(d) Real-State P", AIRR.SCIENCE record ARR-2026-0P333532DY9ZMAZT, https://airr.science/papers/ARR-2026-0P333532DY9ZMAZT/ — src/lean/QuantumCloningEstimation.lean#L175-L185

theorem QuantumCloningEstimation.real_vs_univ_estimation_gap_peak_d3_d4 (d : Int) (hd : 2 ≤ d) :
    3 * (d + 1) - 2 * (d + 2) = d - 1 ∧
    (d + 1) * (d + 2) - 10 * (d - 1) = (d - 3) * (d - 4) ∧
    0 ≤ (d - 3) * (d - 4) := by sorry
