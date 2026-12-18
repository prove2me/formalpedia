-- Prove2me | Theorems.hex_b5.hex_1a.Thm_PriorAgnosticAgg_binRegret_fAlpha_0585_sharp
-- name    : PriorAgnosticAgg.binRegret_fAlpha_0585_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:36:12.052344+00:00
-- url     : https://prove2.me/theorems/b51af61e-b7c8-5084-b2dc-963f8a50d19b
-- title:
--   Sharpness of Theorem 3.2: regret of $f_{0.585}$ reaches $0.025511$
-- statement:
--   This is the sharpness half of Theorem 3.2: the worst-case regret of $f_{0.585}$ on conditionally independent structures is at least $0.025511$. Together with the upper bound $0.025512$ of Theorem 3.2, it pins the worst-case regret to an interval of length $10^{-6}$.
--
--   Take the state space $\Theta=\{\theta_1,\theta_2\}$ with $\theta_1=0.211$, $\theta_2=1$, and prior $\Pr[\theta=\theta_2]=\lambda=0.567$. Each of the two experts receives a binary signal with
--   $$\Pr[s_i=1\mid\theta_1]=u=0.259,\qquad \Pr[s_i=1\mid\theta_2]=v=1,$$
--   and the two signals are conditionally independent given the state. A signal $0$ reveals $\theta_1$, so the expert reports $x^{\dagger}=0.211$. A signal $1$ gives the report
--   $$x^{\ddagger}=\frac{(1-\lambda)u\,\theta_1+\lambda\,\theta_2}{(1-\lambda)u+\lambda}\approx 0.86971 .$$
--   For the log-odds aggregator $f_{0.585}$ of Definition 3.1, the regret $L(f_{0.585}\mid\Theta,\pi)$ of this structure satisfies
--   $$L(f_{0.585}\mid\Theta,\pi)\ \ge\ 0.025511 .$$
--   Its exact value is $0.0255117\ldots$.
--
--   This is the extremal configuration reported in the proof of Theorem 3.2 ($\theta_1=0.21097$, $\theta_2=1$, reports $0.21097$ and $0.87002$ for both experts), rounded to three digits. It shows that the numerical constant of Theorem 3.2 cannot be lowered by more than $10^{-6}$.
--
--   **Formalization Note** The regret is the platform function `binRegret` with parameters $(\theta_1,\theta_2,\lambda,u_1,v_1,u_2,v_2)=(0.211,1,0.567,0.259,1,0.259,1)$.
-- source:
--   arXiv:2604.24517v2, proof of Theorem 3.2, p. 12 (extremal configuration θ1 = 0.21097, θ2 = 1, μ = 0.65866, reports 0.21097 / 0.87002)

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha

namespace PriorAgnosticAgg
theorem binRegret_fAlpha_0585_sharp :
    0.025511 ≤ binRegret (fAlpha 0.585) (211/1000) 1 (567/1000) (259/1000) 1 (259/1000) 1 := by sorry
end PriorAgnosticAgg
