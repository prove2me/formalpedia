-- Prove2me | Theorems.hex_d3.hex_d7.Thm_SchmidtHolonomyMatching_T11_paw_charpoly_identity
-- name    : SchmidtHolonomyMatching.T11_paw_charpoly_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:30:46.222919+00:00
-- url     : https://prove2.me/theorems/d3d71b0d-e7fd-5e11-8668-5d9a229fb976
-- title:
--   T11 paw charpoly identity: T11: Exact Paw 0-strand characteristic polynomial identity
-- statement:
--   T11: Exact Paw 0-strand characteristic polynomial identity.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchmidtHolonomyMatching.T11_paw_charpoly_identity` from `src/lean/SchmidtHolonomyMatching.lean` (`ARR-2026-452ZA11BG59X5SN7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Diamagnetic Dominance, the kappa-Schmidt Matching Polytope Law, Exact Parity-Rigidity of Odd-Cycle Topological Protection, and the Critical Dimension ", AIRR.SCIENCE record ARR-2026-452ZA11BG59X5SN7, https://airr.science/papers/ARR-2026-452ZA11BG59X5SN7/ — src/lean/SchmidtHolonomyMatching.lean#L146-L153

theorem SchmidtHolonomyMatching.T11_paw_charpoly_identity (d L : Int) :
    (d * L - 2 * d) * (d * L - (d + 1)) - 4
    = d * L * (d * L) - (3 * d + 1) * (d * L) + (2 * d * d + 2 * d - 4) := by sorry
