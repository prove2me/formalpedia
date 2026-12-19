-- Prove2me | Theorems.hex_a0.hex_a8.Thm_PriorAgnosticAgg_RegGen_identric_mean_eq
-- name    : PriorAgnosticAgg.RegGen_identric_mean_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:14:43.271209+00:00
-- url     : https://prove2.me/theorems/a0a89225-57c1-5615-b4f9-4319c7e5b551
-- title:
--   The identric mean is general-minimax
-- statement:
--   **The identric mean is general-minimax.** For $x_1\neq x_2$ in $[0,1]$ the identric mean is
--   $$I(x_1,x_2)=\frac1e\left(\frac{x_2^{\,x_2}}{x_1^{\,x_1}}\right)^{\frac1{x_2-x_1}}=\exp\!\Big(\frac{x_2\log x_2-x_1\log x_1}{x_2-x_1}-1\Big),$$
--   and $I(x,x)=x$. With $0\log0=0$, this gives $I(0,x)=x/e$. Let $R_{\mathrm{Gen}}$ be the worst-case expected squared regret over all binary-state information structures with unknown state values (Section 4.2). Then
--   $$R_{\mathrm{Gen}}(I)=\tfrac14 ,$$
--   which is the minimax value (Corollary 4.2).
--
--   The identric mean satisfies $\sqrt{x_1x_2}\le I\le\frac{x_1+x_2}2$. It is the exponential of the average of $\log$ over the interval between the reports, so it is a natural continuous-mean aggregator lying between the geometric and arithmetic means.
--
--   **Formalization Note** The formula uses `Real.log`, for which `log 0 = 0`, so the boundary value $x/e$ comes out of the same expression.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_identric_mean_eq :
    RegGen.{u} (fun x₁ x₂ => if x₁ = x₂ then x₁ else
        Real.exp ((x₂ * Real.log x₂ - x₁ * Real.log x₁) / (x₂ - x₁) - 1))
      = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
