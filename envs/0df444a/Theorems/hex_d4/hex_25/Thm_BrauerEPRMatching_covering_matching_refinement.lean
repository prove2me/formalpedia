-- Prove2me | Theorems.hex_d4.hex_25.Thm_BrauerEPRMatching_covering_matching_refinement
-- name    : BrauerEPRMatching.covering_matching_refinement
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T05:54:20.209686+00:00
-- url     : https://prove2.me/theorems/d4250a24-82ce-55eb-a1ce-3fdeaac44202
-- title:
--   Covering matching refinement: T03: Covering-matching bound improves or equals W + (d-1)*nu
-- statement:
--   T03: Covering-matching bound improves or equals W + (d-1)*nu.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BrauerEPRMatching.covering_matching_refinement` from `src/lean/BrauerEPRMatching.lean` (`ARR-2026-6801D2BV4F822BHZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Edmonds-Blossom Matching Polytope Law for Maximally Entangled Qudit Hamiltonians: Surjective Matching-Filtration Duality, Equality Rigidity, Odd-Dimension T", AIRR.SCIENCE record ARR-2026-6801D2BV4F822BHZ, https://airr.science/papers/ARR-2026-6801D2BV4F822BHZ/ — src/lean/BrauerEPRMatching.lean#L55-L60

theorem BrauerEPRMatching.covering_matching_refinement (d w_M w_F W nu : Int)
    (hd : 2 ≤ d) (hF : w_F ≤ W) (hM : w_M ≤ nu) :
    d * w_M + (w_F - w_M) ≤ W + (d - 1) * nu := by sorry
