-- Prove2me | Theorems.hex_a2.hex_64.Thm_PriorAgnosticAgg_binRegret_fAlpha_one_known_ge
-- name    : PriorAgnosticAgg.binRegret_fAlpha_one_known_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:43:18.064675+00:00
-- url     : https://prove2.me/theorems/a264222c-e8fe-5a8b-a4fd-68b42e6d34dd
-- title:
--   Figure 2 at $\alpha=1$: with $\Theta=\{0,1\}$, $f_1$ has regret $\ge 0.03817$
-- statement:
--   Figure 2 plots, for the canonical known state space $\Theta=\{0,1\}$, the worst-case regret $\mathrm{Reg}_{\Pi^{CI}_{\{0,1\}}}[f_\alpha]$ of the log-odds aggregator
--   $$f_\alpha(x_1,x_2)=\frac{1}{1+\left(\frac{1-x_1}{x_1}\right)^{\alpha}\left(\frac{1-x_2}{x_2}\right)^{\alpha}}$$
--   as $\alpha$ ranges over $[0,1]$; the minimum $\approx0.0225986$ is attained near $\alpha\approx0.517$ (Proposition 3.5). This theorem certifies the right end of the curve, $\alpha=1$, where $f_1(x_1,x_2)=\frac{x_1x_2}{x_1x_2+(1-x_1)(1-x_2)}=g(\tfrac12,x_1,x_2)$ is the Bayesian forecast for prior mean $\tfrac12$.
--
--   Let $\Theta=\{0,1\}$ with prior $\Pr[\theta=1]=\lambda=\tfrac{17}{20}$, and let the two experts be conditionally independent with binary signals that never fire in state $0$: $\Pr[s_i=\mathrm H\mid\theta=0]=0$, $\Pr[s_1=\mathrm H\mid\theta=1]=\tfrac{21}{25}$, $\Pr[s_2=\mathrm H\mid\theta=1]=\tfrac{6}{25}$. Then
--   $$L(f_1\mid\{0,1\},\pi)\;\ge\;0.03817 .$$
--   In particular $\mathrm{Reg}_{\Pi^{CI}_{\{0,1\}}}[f_1]\ge0.03817$, which is about $1.7$ times the value $0.022599$ achieved by $f_{0.5168}$ (Proposition 3.5) and far above the lower bound $(5\sqrt5-11)/8\approx0.022542$.
--
--   The loss occurs when both signals are low. The reports $\tfrac{68}{143}\approx0.476$ and $\tfrac{323}{398}\approx0.812$ each already contain the high prior $0.85$. Pooling them as if the prior were $\tfrac12$ gives $0.796$, while the Bayesian forecast is $0.408$.
--
--   **Formalization Note** $L(f\mid\Theta,\pi)$ for binary-signal structures is the mission's definition `binRegret f θ₁ θ₂ λ u₁ v₁ u₂ v₂` (here with $\theta_1=0$, $\theta_2=1$), and $f_\alpha$ is `fAlpha`, whose boundary convention gives $f=1$ when a report equals $1$.
-- source:
--   arXiv:2604.24517v2, Section 3.3, Figure 2 (sensitivity of the known-{0,1} worst-case regret of f_α to α), pp. 15-16; f_α from Definition 3.1, p. 8; footnote 3 (double counting), p. 9

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha

namespace PriorAgnosticAgg
theorem binRegret_fAlpha_one_known_ge :
    (0.03817 : ℝ) ≤ binRegret (fAlpha 1) 0 1 (17/20) 0 (21/25) 0 (6/25) := by sorry
end PriorAgnosticAgg
