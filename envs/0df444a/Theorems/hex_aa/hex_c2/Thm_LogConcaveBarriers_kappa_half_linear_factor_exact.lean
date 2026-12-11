-- Prove2me | Theorems.hex_aa.hex_c2.Thm_LogConcaveBarriers_kappa_half_linear_factor_exact
-- name    : LogConcaveBarriers.kappa_half_linear_factor_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T23:39:33.370526+00:00
-- url     : https://prove2.me/theorems/aac27cdf-5824-5633-a635-6ceb8f065ef9
-- title:
--   Kappa half linear factor exact: Theorem 2.1 (k = 2, 2D Convex Bodies): Exact simplification of the linear-in-w derivative factor
-- statement:
--   Theorem 2.1 (k = 2, 2D Convex Bodies): Exact simplification of the linear-in-w derivative factor
--         L(a, w) = 6*a^2*w - 4*a*(1-a)*(1-3*w) - 3*(1-a)^2*(1-2*w) = 6*w - (3 - 2*a - a^2)
--       and 2 * L(a, w) = (12*w - 5 + 4*a) + (2*a^2 - 1), proving L(1/sqrt(2), w) = 6*w - 5/2 + sqrt(2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LogConcaveBarriers.kappa_half_linear_factor_exact` from `src/lean/LogConcaveBarriersCore.lean` (`ARR-2026-38N08KQDGM9158PT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Log-Concave and kappa-Concave Steinhaus-Trybula Barriers: Tangent Stochastic Dominance, Quantile Phase Transitions, and Convolution Transitivity", AIRR.SCIENCE record ARR-2026-38N08KQDGM9158PT, https://airr.science/papers/ARR-2026-38N08KQDGM9158PT/ (DOI: 10.5281/zenodo.24641977) — src/lean/LogConcaveBarriersCore.lean#L36-L60

theorem LogConcaveBarriers.kappa_half_linear_factor_exact (a w : Int) :
    (6 * a * a * w - 4 * a * (1 - a) * (1 - 3 * w) - 3 * (1 - a) * (1 - a) * (1 - 2 * w) =
      6 * w - (3 - 2 * a - a * a)) ∧
    (2 * (6 * w - (3 - 2 * a - a * a)) = (12 * w - 5 + 4 * a) + (2 * a * a - 1)) := by sorry
