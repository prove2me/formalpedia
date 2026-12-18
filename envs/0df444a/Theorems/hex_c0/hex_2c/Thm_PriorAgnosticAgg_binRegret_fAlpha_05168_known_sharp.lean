-- Prove2me | Theorems.hex_c0.hex_2c.Thm_PriorAgnosticAgg_binRegret_fAlpha_05168_known_sharp
-- name    : PriorAgnosticAgg.binRegret_fAlpha_05168_known_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:40:11.735053+00:00
-- url     : https://prove2.me/theorems/c02cd46b-e0bf-5ec9-83c8-cc594d7d078f
-- title:
--   Sharpness of Proposition 3.5: regret of $f_{0.5168}$ reaches $0.022598$
-- statement:
--   This is the sharpness half of Proposition 3.5: with the state space known to be $\{0,1\}$, the worst-case regret of $f_{0.5168}$ is at least $0.022598$. Together with the upper bound $0.022599$ of Proposition 3.5, it pins the worst-case regret to an interval of length $10^{-6}$.
--
--   Take $\Theta=\{0,1\}$ with prior $\Pr[\theta=1]=\lambda=0.813$. Expert 1 receives a binary signal with
--   $$\Pr[s_1=1\mid\theta=0]=u_1=0.009,\qquad \Pr[s_1=1\mid\theta=1]=v_1=0.9428 .$$
--   Expert 2 is uninformative: $u_2=v_2=1$, so expert 2 always reports the prior mean $0.813$. Expert 1 reports
--   $$x_1^{\dagger}=\frac{21138}{105373}\approx 0.2006\quad\text{or}\quad x_1^{\ddagger}=\frac{1277494}{1280299}\approx 0.99781 .$$
--   For the log-odds aggregator $f_{0.5168}$ of Definition 3.1,
--   $$L(f_{0.5168}\mid\Theta,\pi)\ \ge\ 0.022598 .$$
--   Its exact value is $0.02259861\ldots$.
--
--   This is the worst-case instance reported after Proposition 3.5 ($\mu=0.81293$; expert 1 reports $0.20043$ and $0.99783$; expert 2 reports $0.81293$), rounded. It shows that the constant $0.022599$ cannot be lowered by more than $10^{-6}$.
--
--   **Formalization Note** The regret is the platform function `binRegret` with $(\theta_1,\theta_2,\lambda,u_1,v_1,u_2,v_2)=(0,1,0.813,0.009,0.9428,1,1)$.
-- source:
--   arXiv:2604.24517v2, discussion after Proposition 3.5, p. 15 (worst-case instance μ = 0.81293, reports 0.20043 / 0.99783 and 0.81293)

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha

namespace PriorAgnosticAgg
theorem binRegret_fAlpha_05168_known_sharp :
    0.022598 ≤ binRegret (fAlpha 0.5168) 0 1 (813/1000) (9/1000) (2357/2500) 1 1 := by sorry
end PriorAgnosticAgg
