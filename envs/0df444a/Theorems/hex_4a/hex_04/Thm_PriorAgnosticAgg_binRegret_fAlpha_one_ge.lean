-- Prove2me | Theorems.hex_4a.hex_04.Thm_PriorAgnosticAgg_binRegret_fAlpha_one_ge
-- name    : PriorAgnosticAgg.binRegret_fAlpha_one_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:27:08.9182+00:00
-- url     : https://prove2.me/theorems/4a048263-8c52-5b83-a1c0-9c372eb91395
-- title:
--   Figure 1 at $\alpha=1$: naive log-odds pooling $f_1$ has regret $\ge 0.04179$
-- statement:
--   Figure 1 plots the worst-case regret $\mathrm{Reg}_{\Pi^{CI}}[f_\alpha]$ of the log-odds aggregator
--   $$f_\alpha(x_1,x_2)=\frac{1}{1+\left(\frac{1-x_1}{x_1}\right)^{\alpha}\left(\frac{1-x_2}{x_2}\right)^{\alpha}}$$
--   for every $\alpha\in[0,1]$, and the minimum is near $\alpha\approx0.585$ with value $0.025512$. This theorem certifies a point at the right end of the curve, $\alpha=1$, where $f_1(x_1,x_2)=\frac{x_1x_2}{x_1x_2+(1-x_1)(1-x_2)}$ is the naive Bayesian pooling rule that adds the two reported log-odds (footnote 3: it double counts the prior).
--
--   Take the state space $\Theta=\{\theta_1,\theta_2\}=\{\tfrac{29}{100},1\}$ with prior $\Pr[\theta=\theta_2]=\lambda=\tfrac{14}{25}$, and two conditionally independent experts with identical binary signals: $\Pr[s_i=\mathrm{H}\mid\theta_1]=u=\tfrac{21}{100}$ and $\Pr[s_i=\mathrm{H}\mid\theta_2]=v=1$. Then the regret of $f_1$ on this information structure satisfies
--   $$L(f_1\mid\Theta,\pi)\;\ge\;0.04179 .$$
--   In particular $\mathrm{Reg}_{\Pi^{CI}}[f_1]\ge0.04179$, which is far above the $0.025512$ attained by $f_{0.585}$ (Theorem 3.2) and the lower bound $31/1326\approx0.023379$ (Theorem 3.4). Tempering the log-odds with $\alpha<1$ is therefore essential.
--
--   The loss comes from the mixed profile: the low signal reveals $\theta_1$, so the Bayesian forecast is $\theta_1=0.29$, while $f_1$ combines the two reports $0.8994$ and $0.29$ into about $0.785$.
--
--   **Formalization Note** $L(f\mid\Theta,\pi)$ for binary-signal structures is the mission's definition `binRegret f θ₁ θ₂ λ u₁ v₁ u₂ v₂` (proof of Theorem 3.2, pp. 11-12), and $f_\alpha$ is `fAlpha`.
-- source:
--   arXiv:2604.24517v2, Section 3.2, Figure 1 (worst-case regret of f_α for α ∈ {0,0.001,...,1}), p. 12; f_α from Definition 3.1, p. 8; footnote 3 (double counting), p. 9

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha

namespace PriorAgnosticAgg
theorem binRegret_fAlpha_one_ge :
    (0.04179 : ℝ) ≤ binRegret (fAlpha 1) (29/100) 1 (14/25) (21/100) 1 (21/100) 1 := by sorry
end PriorAgnosticAgg
