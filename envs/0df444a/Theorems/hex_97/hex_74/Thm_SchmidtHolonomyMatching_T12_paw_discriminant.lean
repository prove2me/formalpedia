-- Prove2me | Theorems.hex_97.hex_74.Thm_SchmidtHolonomyMatching_T12_paw_discriminant
-- name    : SchmidtHolonomyMatching.T12_paw_discriminant
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:30:52.095962+00:00
-- url     : https://prove2.me/theorems/9774edff-aaa4-5e2d-a8d4-fb95443c7332
-- title:
--   T12 paw discriminant: T12: Exact Paw discriminant identity: (3d+1)^2 - 4*(2d^2+2d-4) = d^2 - 2d + 17
-- statement:
--   T12: Exact Paw discriminant identity: (3d+1)^2 - 4*(2d^2+2d-4) = d^2 - 2d + 17.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchmidtHolonomyMatching.T12_paw_discriminant` from `src/lean/SchmidtHolonomyMatching.lean` (`ARR-2026-452ZA11BG59X5SN7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Diamagnetic Dominance, the kappa-Schmidt Matching Polytope Law, Exact Parity-Rigidity of Odd-Cycle Topological Protection, and the Critical Dimension ", AIRR.SCIENCE record ARR-2026-452ZA11BG59X5SN7, https://airr.science/papers/ARR-2026-452ZA11BG59X5SN7/ — src/lean/SchmidtHolonomyMatching.lean#L155-L162

theorem SchmidtHolonomyMatching.T12_paw_discriminant (d : Int) :
    (3 * d + 1) * (3 * d + 1) - 4 * (2 * d * d + 2 * d - 4)
    = d * d - 2 * d + 17 := by sorry
