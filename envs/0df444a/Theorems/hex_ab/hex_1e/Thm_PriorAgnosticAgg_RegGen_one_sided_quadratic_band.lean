-- Prove2me | Theorems.hex_ab.hex_1e.Thm_PriorAgnosticAgg_RegGen_one_sided_quadratic_band
-- name    : PriorAgnosticAgg.RegGen_one_sided_quadratic_band
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:22:40.040566+00:00
-- url     : https://prove2.me/theorems/ab1e0dfb-8f1d-5ea3-9e71-34f01bb4fada
-- title:
--   One-sided quadratic band $A\le f\le A+\tfrac{31}{50}(x_1-x_2)^2$ is general-minimax
-- statement:
--   **One-sided quadratic band above the arithmetic mean.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all binary-state information structures (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). Let $A(x)=(x_1+x_2)/2$. Every measurable $f$ with
--   $$A(x)\ \le\ f(x_1,x_2)\ \le\ \min\Bigl\{1,\ A(x)+\tfrac{31}{50}(x_1-x_2)^2\Bigr\}\qquad\text{on }[0,1]^2$$
--   satisfies $R_{\mathrm{Gen}}(f)=\tfrac14$.
--
--   Compared with the two-sided quadratic tube, where the deviation from $A$ is bounded by $\tfrac25(x_1-x_2)^2$, allowing deviation in only one direction raises the admissible constant to $\tfrac{31}{50}$. This constant is nearly optimal: the aggregator $A+\kappa(x_1-x_2)^2$ fails for $\kappa\ge0.63$.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_one_sided_quadratic_band (f : ℝ → ℝ → ℝ) (hfm : Measurable (Function.uncurry f))
    (hband : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      (x₁ + x₂) / 2 ≤ f x₁ x₂ ∧ f x₁ x₂ ≤ (x₁ + x₂) / 2 + 31 / 50 * (x₁ - x₂) ^ 2 ∧ f x₁ x₂ ≤ 1) :
    RegGen.{u} f = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
