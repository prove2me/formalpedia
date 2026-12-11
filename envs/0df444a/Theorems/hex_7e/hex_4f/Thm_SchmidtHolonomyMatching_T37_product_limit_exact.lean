-- Prove2me | Theorems.hex_7e.hex_4f.Thm_SchmidtHolonomyMatching_T37_product_limit_exact
-- name    : SchmidtHolonomyMatching.T37_product_limit_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:33:02.737129+00:00
-- url     : https://prove2.me/theorems/7e4f38b5-98b3-55de-93ea-9627b638d563
-- title:
--   T37 product limit exact: T37: Exact alignment improvement at kappa = 1 (product limit): 1/(2 - 1) = 1
-- statement:
--   T37: Exact alignment improvement at kappa = 1 (product limit): 1/(2 - 1) = 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchmidtHolonomyMatching.T37_product_limit_exact` from `src/lean/SchmidtHolonomyMatching.lean` (`ARR-2026-452ZA11BG59X5SN7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Diamagnetic Dominance, the kappa-Schmidt Matching Polytope Law, Exact Parity-Rigidity of Odd-Cycle Topological Protection, and the Critical Dimension ", AIRR.SCIENCE record ARR-2026-452ZA11BG59X5SN7, https://airr.science/papers/ARR-2026-452ZA11BG59X5SN7/ — src/lean/SchmidtHolonomyMatching.lean#L413-L418

theorem SchmidtHolonomyMatching.T37_product_limit_exact (q : Int) (hq : 0 < q) :
    q / (2 * q - q) = 1 := by sorry
