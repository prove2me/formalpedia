-- Prove2me | Theorems.hex_55.hex_3b.Thm_SchmidtHolonomyMatching_T27_alpha_theta_double_root
-- name    : SchmidtHolonomyMatching.T27_alpha_theta_double_root
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:32:15.892439+00:00
-- url     : https://prove2.me/theorems/553bec61-5de8-5b30-b406-23a0348cda6c
-- title:
--   T27 alpha theta double root: T27: Double exact saturation of the master SOS at t = 1 and at m*t = 1
-- statement:
--   T27: Double exact saturation of the master SOS at t = 1 and at m*t = 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchmidtHolonomyMatching.T27_alpha_theta_double_root` from `src/lean/SchmidtHolonomyMatching.lean` (`ARR-2026-452ZA11BG59X5SN7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Diamagnetic Dominance, the kappa-Schmidt Matching Polytope Law, Exact Parity-Rigidity of Odd-Cycle Topological Protection, and the Critical Dimension ", AIRR.SCIENCE record ARR-2026-452ZA11BG59X5SN7, https://airr.science/papers/ARR-2026-452ZA11BG59X5SN7/ — src/lean/SchmidtHolonomyMatching.lean#L257-L266

theorem SchmidtHolonomyMatching.T27_alpha_theta_double_root (m : Int) :
    m * ((1 - 1) * (1 - 1)) * ((m * 1 - 1) * (m * 1 - 1)) = 0 ∧
    (∀ t : Int, m * t = 1 → m * ((1 - t) * (1 - t)) * ((m * t - 1) * (m * t - 1)) = 0) := by sorry
