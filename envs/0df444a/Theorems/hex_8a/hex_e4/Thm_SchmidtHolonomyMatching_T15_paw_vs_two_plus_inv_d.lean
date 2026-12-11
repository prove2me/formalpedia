-- Prove2me | Theorems.hex_8a.hex_e4.Thm_SchmidtHolonomyMatching_T15_paw_vs_two_plus_inv_d
-- name    : SchmidtHolonomyMatching.T15_paw_vs_two_plus_inv_d
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:31:09.980817+00:00
-- url     : https://prove2.me/theorems/8ae45a98-c2b7-543f-ad95-fb1305627d5d
-- title:
--   T15 paw vs two plus inv d: T15: Paw vs 2 + 1/d: exact crossing at d = 4 (9/4 = 2 + 1/4)
-- statement:
--   T15: Paw vs 2 + 1/d: exact crossing at d = 4 (9/4 = 2 + 1/4).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchmidtHolonomyMatching.T15_paw_vs_two_plus_inv_d` from `src/lean/SchmidtHolonomyMatching.lean` (`ARR-2026-452ZA11BG59X5SN7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Diamagnetic Dominance, the kappa-Schmidt Matching Polytope Law, Exact Parity-Rigidity of Odd-Cycle Topological Protection, and the Critical Dimension ", AIRR.SCIENCE record ARR-2026-452ZA11BG59X5SN7, https://airr.science/papers/ARR-2026-452ZA11BG59X5SN7/ — src/lean/SchmidtHolonomyMatching.lean#L176-L180

theorem SchmidtHolonomyMatching.T15_paw_vs_two_plus_inv_d (d : Int) :
    (d * d - 2 * d + 17) - (d + 1) * (d + 1) = 16 - 4 * d := by sorry
