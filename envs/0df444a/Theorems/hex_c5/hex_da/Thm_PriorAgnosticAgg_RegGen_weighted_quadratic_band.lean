-- Prove2me | Theorems.hex_c5.hex_da.Thm_PriorAgnosticAgg_RegGen_weighted_quadratic_band
-- name    : PriorAgnosticAgg.RegGen_weighted_quadratic_band
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:38:49.513071+00:00
-- url     : https://prove2.me/theorems/c5dae93d-b591-51ba-a8ac-8801bca3ef4f
-- title:
--   Weighted quadratic band: $1-Q_w(1-x)\le f\le Q_w(x)$ is general-minimax
-- statement:
--   **Weighted quadratic band.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret over all binary-state information structures (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). Fix a weight $w\in[0,1]$ and write
--   $$Q_w(x_1,x_2)=\sqrt{w\,x_1^2+(1-w)\,x_2^2}$$
--   for the weighted quadratic mean. If $f$ is measurable and, for all $x_1,x_2\in[0,1]$,
--   $$1-Q_w(1-x_1,1-x_2)\ \le\ f(x_1,x_2)\ \le\ Q_w(x_1,x_2),$$
--   then
--   $$R_{\mathrm{Gen}}(f)=\tfrac14 .$$
--   In particular $R_{\mathrm{Gen}}(Q_w)=\tfrac14$ for every weight $w$.
--
--   The band contains the weighted pool $wx_1+(1-w)x_2$ and every weighted power mean $\bigl(wx_1^p+(1-w)x_2^p\bigr)^{1/p}$ with $1\le p\le2$. It also contains every measurable aggregator that switches among these from point to point, including ones that cross the weighted pool. Unlike the symmetric sandwiches, it applies to aggregators that weight the two experts unequally.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_weighted_quadratic_band (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (∀ f : ℝ → ℝ → ℝ, Measurable (Function.uncurry f) →
      (∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
        1 - Real.sqrt (w * (1 - x₁) ^ 2 + (1 - w) * (1 - x₂) ^ 2) ≤ f x₁ x₂ ∧
        f x₁ x₂ ≤ Real.sqrt (w * x₁ ^ 2 + (1 - w) * x₂ ^ 2)) →
      RegGen.{u} f = ((1 / 4 : ℝ) : EReal)) ∧
    RegGen.{u} (fun x₁ x₂ => Real.sqrt (w * x₁ ^ 2 + (1 - w) * x₂ ^ 2)) = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
