-- Prove2me | Theorems.hex_81.hex_02.Thm_PriorAgnosticAgg_binRegret_average_prior_ge
-- name    : PriorAgnosticAgg.binRegret_average_prior_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:37:33.477861+00:00
-- url     : https://prove2.me/theorems/81023750-b124-5d81-98db-93d17014b870
-- title:
--   Average Prior aggregator has worst-case regret above $0.03106$ (Table 2)
-- statement:
--   The Average Prior scheme of Arieli et al. (2018) treats the average of the two reports as the prior mean. It outputs the Bayesian forecast $g\big(\tfrac{x_1+x_2}{2},x_1,x_2\big)$, where
--   $$g(\mu,x_1,x_2)=\frac{x_1x_2(1-\mu)}{x_1x_2(1-\mu)+(1-x_1)(1-x_2)\mu}.$$
--
--   Consider the unknown state space $\Theta=\{\tfrac{9}{40},1\}$ with prior $\Pr[\theta=1]=\lambda=\tfrac58$. The experts have conditionally independent binary signals:
--   1. expert 1 has $\Pr[s_1=1\mid\theta_1]=\tfrac14$ and $\Pr[s_1=1\mid\theta_2]=1$;
--   2. expert 2 has $\Pr[s_2=1\mid\theta_1]=\tfrac34$ and $\Pr[s_2=1\mid\theta_2]=0$.
--
--   On this structure the Average Prior aggregator has regret
--   $$L(f\mid\Theta,\pi)\ \ge\ 0.03106 .$$
--   Hence its worst-case regret in the unknown-state-space setting is at least $0.03106$. This matches the value $0.0311$ in Table 2 and exceeds the $0.025512$ guaranteed by $f_{0.585}$ (Theorem 3.2).
--
--   **Formalization Note** The aggregator is given by its closed formula with $\hat\mu=(x_1+x_2)/2$; all reports in this instance lie in $(0,1)$.
-- source:
--   arXiv:2604.24517v2, Table 2, p. 13 (Average Prior, worst-case regret 0.0311) and the definition of g(mu,x1,x2), p. 12

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg
theorem binRegret_average_prior_ge :
    (3106 : ℝ) / 100000 ≤ binRegret (fun x₁ x₂ => x₁ * x₂ * (1 - (x₁ + x₂) / 2) /
        (x₁ * x₂ * (1 - (x₁ + x₂) / 2) + (1 - x₁) * (1 - x₂) * ((x₁ + x₂) / 2)))
      (9/40) 1 (5/8) (1/4) 1 (3/4) 0 := by sorry
end PriorAgnosticAgg
