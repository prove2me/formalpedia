-- Prove2me | Theorems.hex_b4.hex_32.Thm_PriorAgnosticAgg_RegGen_weighted_quartic_band
-- name    : PriorAgnosticAgg.RegGen_weighted_quartic_band
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:41:32.428868+00:00
-- url     : https://prove2.me/theorems/b4323c0f-c0a5-5471-ae2b-9df759f9a4a8
-- title:
--   Weighted quartic band: $1-Q_w(1-x)\le f\le M_{4,w}(x)$ is general-minimax
-- statement:
--   **Weighted quartic band.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret over all binary-state information structures (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). Fix a weight $w\in[0,1]$ and write
--   $$Q_w(x_1,x_2)=\sqrt{w\,x_1^2+(1-w)\,x_2^2},\qquad M_{4,w}(x_1,x_2)=\bigl(w\,x_1^4+(1-w)\,x_2^4\bigr)^{1/4}.$$
--   If $f$ is measurable and, for all $x_1,x_2\in[0,1]$,
--   $$1-Q_w(1-x_1,1-x_2)\ \le\ f(x_1,x_2)\ \le\ M_{4,w}(x_1,x_2),$$
--   then
--   $$R_{\mathrm{Gen}}(f)=\tfrac14 .$$
--   In particular the weighted quartic mean is minimax: $R_{\mathrm{Gen}}(M_{4,w})=\tfrac14$ for every weight $w$.
--
--   This strengthens [the weighted quadratic band](p2m:theorem/c5dae93d-b591-51ba-a8ac-8801bca3ef4f), whose upper end $Q_w$ lies below $M_{4,w}$. For $w=\tfrac12$ it contains the sandwich $A\le f\le M_4$. The band contains every weighted power mean $\bigl(wx_1^p+(1-w)x_2^p\bigr)^{1/p}$ with $1\le p\le4$, and any measurable aggregator that moves between them, even across the weighted pool $wx_1+(1-w)x_2$.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_weighted_quartic_band (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (∀ f : ℝ → ℝ → ℝ, Measurable (Function.uncurry f) →
      (∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
        1 - Real.sqrt (w * (1 - x₁) ^ 2 + (1 - w) * (1 - x₂) ^ 2) ≤ f x₁ x₂ ∧
        f x₁ x₂ ≤ Real.sqrt (Real.sqrt (w * x₁ ^ 4 + (1 - w) * x₂ ^ 4))) →
      RegGen.{u} f = ((1 / 4 : ℝ) : EReal)) ∧
    RegGen.{u} (fun x₁ x₂ => Real.sqrt (Real.sqrt (w * x₁ ^ 4 + (1 - w) * x₂ ^ 4)))
      = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
