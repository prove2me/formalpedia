-- Prove2me | Theorems.hex_6b.hex_53.Thm_PriorAgnosticAgg_Reg_fAlpha_zero_eq_quarter
-- name    : PriorAgnosticAgg.Reg_fAlpha_zero_eq_quarter
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:33:42.766828+00:00
-- url     : https://prove2.me/theorems/6b536ad5-68d8-5cde-9aed-ee481c8dbcd1
-- title:
--   $\mathrm{Reg}_{\Pi^{CI}}[f_0]=1/4$, also with $\Theta=\{0,1\}$ (left endpoint of Figures 1–2)
-- statement:
--   Figures 1 and 2 plot the worst-case regret of the log-odds aggregator
--   $$f_\alpha(x_1,x_2)=\frac{1}{1+\left(\frac{1-x_1}{x_1}\right)^{\alpha}\left(\frac{1-x_2}{x_2}\right)^{\alpha}}$$
--   (Definition 3.1) against $\alpha\in[0,1]$. This theorem determines the left endpoint exactly. For $\alpha=0$, the aggregator outputs $\tfrac12$ whenever both reports are interior, and
--   $$\mathrm{Reg}_{\Pi^{CI}}[f_0]=\tfrac14\qquad\text{and}\qquad \mathrm{Reg}_{\Pi^{CI}_{\{0,1\}}}[f_0]=\tfrac14 .$$
--   Here the first supremum ranges over all state spaces $\{\theta_1\le\theta_2\}\subset[0,1]$, all priors and all conditionally independent information structures. The second ranges over those with the known state space $\{0,1\}$.
--
--   Thus at $\alpha=0$ the aggregator is no better than the constant forecast $\tfrac12$, whose worst-case regret is also $\tfrac14$. The optimized $f_{0.585}$ improves on this by a factor of about ten (Theorem 3.2).
--
--   **Formalization Note** $\mathrm{Reg}_{\Pi^{CI}}$ is `RegCI`, and the known-state class is `fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1`, both valued in `EReal`. $f_\alpha$ is `fAlpha`, whose boundary convention outputs $0$ or $1$ when a report is $0$ or $1$.
-- source:
--   arXiv:2604.24517v2, Figure 1 (p. 12) and Figure 2 (p. 16), left endpoint α = 0; f_α from Definition 3.1, p. 8

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha

universe u
namespace PriorAgnosticAgg
theorem Reg_fAlpha_zero_eq_quarter :
    RegCI.{u} (fAlpha 0) = ((1 / 4 : ℝ) : EReal) ∧
    Reg.{u} (fAlpha 0) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
