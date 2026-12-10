-- Prove2me | Theorems.hex_6f.hex_d3.Thm_BrauerEPRMatching_column_sum_matching_bound
-- name    : BrauerEPRMatching.column_sum_matching_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T05:48:23.8643+00:00
-- url     : https://prove2.me/theorems/6fd3ee3a-245e-58d5-8f03-a65564b1e195
-- title:
--   Column sum matching bound: T02: Column-sum upper bound by total weight W and maximum matching nu
-- statement:
--   T02: Column-sum upper bound by total weight W and maximum matching nu.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BrauerEPRMatching.column_sum_matching_bound` from `src/lean/BrauerEPRMatching.lean` (`ARR-2026-6801D2BV4F822BHZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Edmonds-Blossom Matching Polytope Law for Maximally Entangled Qudit Hamiltonians: Surjective Matching-Filtration Duality, Equality Rigidity, Odd-Dimension T", AIRR.SCIENCE record ARR-2026-6801D2BV4F822BHZ, https://airr.science/papers/ARR-2026-6801D2BV4F822BHZ/ — src/lean/BrauerEPRMatching.lean#L45-L53

theorem BrauerEPRMatching.column_sum_matching_bound (d w_M w_F W nu : Int)
    (hd : 1 ≤ d) (hF : w_F ≤ W) (hM : w_M ≤ nu) :
    w_F + (d - 1) * w_M ≤ W + (d - 1) * nu := by sorry
