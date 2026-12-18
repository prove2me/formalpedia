-- Prove2me | Theorems.hex_d0.hex_bf.Thm_PriorAgnosticAgg_binRegret_fAlphaGamma_sharp
-- name    : PriorAgnosticAgg.binRegret_fAlphaGamma_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:46:48.042508+00:00
-- url     : https://prove2.me/theorems/d0bf3b48-1265-5483-8d80-4760c2e2c88b
-- title:
--   Sharpness of Proposition 5.3: regret of $f_{\alpha,\gamma}$ reaches $0.022762$
-- statement:
--   This is the sharpness half of Proposition 5.3: the worst-case regret of the generalized log-odds aggregator $f_{\alpha,\gamma}$ with $\alpha=0.656089$ and $\gamma=0.498268$ is at least $0.022762$. The paper reports the maximum $0.022763$; this result pins the worst case to within $10^{-6}$ of that value.
--
--   Take the state space $\Theta=\{\theta_1,\theta_2\}$ with $\theta_1=0$, $\theta_2=0.7957$, and prior $\Pr[\theta=\theta_2]=\lambda=0.627$, so the prior mean is
--   $$\mu=(1-\lambda)\theta_1+\lambda\theta_2=0.4989039 .$$
--   Each expert receives a binary signal with
--   $$\Pr[s_i=1\mid\theta_1]=u=0,\qquad \Pr[s_i=1\mid\theta_2]=v=0.824,$$
--   conditionally independently. A signal $1$ reveals $\theta_2$, so the expert reports $0.7957$. A signal $0$ gives the report $\frac{54879429}{302095000}\approx 0.18166$. For the aggregator $f_{\alpha,\gamma}$ of Definition 5.2 with this prior mean,
--   $$L(f_{0.656089,\,0.498268}\mid\Theta,\pi)\ \ge\ 0.022762 .$$
--   Its exact value is $0.0227627\ldots$.
--
--   This is the extremal configuration reported in the proof of Proposition 5.3 ($\theta_1=0$, $\theta_2=0.79570$, $\mu=0.49908$, reports $0.18165$ and $0.79570$ for both experts), rounded.
--
--   **Formalization Note** The regret is the platform function `binRegret` with $(\theta_1,\theta_2,\lambda,u_1,v_1,u_2,v_2)=(0,0.7957,0.627,0,0.824,0,0.824)$, and the aggregator is `fAlphaGamma` evaluated at $\mu=(1-\lambda)\theta_1+\lambda\theta_2$.
-- source:
--   arXiv:2604.24517v2, proof of Proposition 5.3, p. 24 (configuration θ1 = 0, θ2 = 0.79570, μ = 0.49908, reports 0.18165 / 0.79570)

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
import Definitions.hex_d9.hex_e1.Def_PriorAgnosticAgg_fAlphaGamma

namespace PriorAgnosticAgg
theorem binRegret_fAlphaGamma_sharp :
    0.022762 ≤ binRegret (fAlphaGamma 0.656089 0.498268 ((1 - 627/1000) * 0 + 627/1000 * (7957/10000)))
      0 (7957/10000) (627/1000) 0 (103/125) 0 (103/125) := by sorry
end PriorAgnosticAgg
