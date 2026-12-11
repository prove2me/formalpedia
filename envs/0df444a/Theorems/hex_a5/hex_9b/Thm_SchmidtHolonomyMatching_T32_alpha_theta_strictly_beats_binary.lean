-- Prove2me | Theorems.hex_a5.hex_9b.Thm_SchmidtHolonomyMatching_T32_alpha_theta_strictly_beats_binary
-- name    : SchmidtHolonomyMatching.T32_alpha_theta_strictly_beats_binary
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:32:33.801187+00:00
-- url     : https://prove2.me/theorems/a59b19ae-cb35-522f-b190-0337fd207806
-- title:
--   T32 alpha theta strictly beats binary: T32: Strict beyond-half improvement: (d^2+d-1)/(d(2d-1)) > (d+1)/(2d) > 1/2 for ALL d >= 2
-- statement:
--   T32: Strict beyond-half improvement: (d^2+d-1)/(d(2d-1)) > (d+1)/(2d) > 1/2 for ALL d >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchmidtHolonomyMatching.T32_alpha_theta_strictly_beats_binary` from `src/lean/SchmidtHolonomyMatching.lean` (`ARR-2026-452ZA11BG59X5SN7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Diamagnetic Dominance, the kappa-Schmidt Matching Polytope Law, Exact Parity-Rigidity of Odd-Cycle Topological Protection, and the Critical Dimension ", AIRR.SCIENCE record ARR-2026-452ZA11BG59X5SN7, https://airr.science/papers/ARR-2026-452ZA11BG59X5SN7/ — src/lean/SchmidtHolonomyMatching.lean#L336-L350

theorem SchmidtHolonomyMatching.T32_alpha_theta_strictly_beats_binary (d : Int) (hd : 2 ≤ d) :
    (d + 1) * (2 * d - 1) < 2 * (d * d + d - 1) ∧
    d * (2 * d - 1) < 2 * (d * d + d - 1) := by sorry
