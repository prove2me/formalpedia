-- Prove2me | Theorems.hex_98.hex_39.Thm_SchmidtHolonomyMatching_T09_horn_rearrangement_2
-- name    : SchmidtHolonomyMatching.T09_horn_rearrangement_2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:30:39.769577+00:00
-- url     : https://prove2.me/theorems/98393516-ae53-5c39-8024-35daa4726e02
-- title:
--   T09 horn rearrangement 2: T09: 2-term Horn multiplicative trace inequality core (rearrangement)
-- statement:
--   T09: 2-term Horn multiplicative trace inequality core (rearrangement).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchmidtHolonomyMatching.T09_horn_rearrangement_2` from `src/lean/SchmidtHolonomyMatching.lean` (`ARR-2026-452ZA11BG59X5SN7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Diamagnetic Dominance, the kappa-Schmidt Matching Polytope Law, Exact Parity-Rigidity of Odd-Cycle Topological Protection, and the Critical Dimension ", AIRR.SCIENCE record ARR-2026-452ZA11BG59X5SN7, https://airr.science/papers/ARR-2026-452ZA11BG59X5SN7/ — src/lean/SchmidtHolonomyMatching.lean#L119-L126

theorem SchmidtHolonomyMatching.T09_horn_rearrangement_2 (s1 s2 t1 t2 : Int) (hs : s2 ≤ s1) (ht : t2 ≤ t1) :
    s1 * t2 + s2 * t1 ≤ s1 * t1 + s2 * t2 := by sorry
