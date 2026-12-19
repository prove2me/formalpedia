-- Prove2me | Theorems.hex_b3.hex_43.Thm_PriorAgnosticAgg_RegGen_one_sided_quadratic_band_lower
-- name    : PriorAgnosticAgg.RegGen_one_sided_quadratic_band_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:24:20.53247+00:00
-- url     : https://prove2.me/theorems/b343e09c-e413-5ab3-8fc6-43fa2d45a755
-- title:
--   One-sided quadratic band $A-\tfrac{31}{50}(x_1-x_2)^2\le f\le A$ is general-minimax
-- statement:
--   **One-sided quadratic band below the arithmetic mean.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all binary-state information structures (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). Let $A(x)=(x_1+x_2)/2$. Every measurable $f$ with
--   $$\max\Bigl\{0,\ A(x)-\tfrac{31}{50}(x_1-x_2)^2\Bigr\}\ \le\ f(x_1,x_2)\ \le\ A(x)\qquad\text{on }[0,1]^2$$
--   satisfies $R_{\mathrm{Gen}}(f)=\tfrac14$.
--
--   This is the mirror image, under the relabelling $x\mapsto1-x$, of the one-sided band above the mean. Aggregators that shade the average towards the less extreme report, by at most $0.62(x_1-x_2)^2$, remain minimax-optimal.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_one_sided_quadratic_band_lower (f : ℝ → ℝ → ℝ) (hfm : Measurable (Function.uncurry f))
    (hband : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      0 ≤ f x₁ x₂ ∧ (x₁ + x₂) / 2 - 31 / 50 * (x₁ - x₂) ^ 2 ≤ f x₁ x₂ ∧ f x₁ x₂ ≤ (x₁ + x₂) / 2) :
    RegGen.{u} f = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
