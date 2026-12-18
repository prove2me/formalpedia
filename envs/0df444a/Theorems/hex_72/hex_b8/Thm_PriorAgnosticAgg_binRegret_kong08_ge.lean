-- Prove2me | Theorems.hex_72.hex_b8.Thm_PriorAgnosticAgg_binRegret_kong08_ge
-- name    : PriorAgnosticAgg.binRegret_kong08_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:43:25.985729+00:00
-- url     : https://prove2.me/theorems/72b853c7-08e2-5e62-8f90-3cc701b5f41e
-- title:
--   Kong et al. aggregator ($\hat\lambda=0.8$) has regret at least $0.032$ with unknown states
-- statement:
--   Kong et al. (2024) aggregate reports $(x_1,x_2)$ with the rule of equation (7):
--   $$f^{\hat\lambda}_{ap}(x_1,x_2)=\frac{(1-\hat\mu)^{2\hat\lambda-1}x_1x_2}{(1-\hat\mu)^{2\hat\lambda-1}x_1x_2+\hat\mu^{2\hat\lambda-1}(1-x_1)(1-x_2)},\qquad \hat\mu=\frac{x_1+x_2}{2}.$$
--   The paper evaluates this rule with the tuned parameter $\hat\lambda=0.8$.
--
--   Consider the unknown state space $\Theta=\{\tfrac14,1\}$ with prior $\Pr[\theta=1]=\tfrac58$. Each expert receives a conditionally independent binary signal with $\Pr[s_i=1\mid\theta_1]=\tfrac14$ and $\Pr[s_i=1\mid\theta_2]=1$. On this structure the regret of $f^{0.8}_{ap}$ satisfies
--   $$L\big(f^{0.8}_{ap}\mid\Theta,\pi\big)\ \ge\ 0.032 .$$
--
--   Hence the worst-case regret of this rule in the unknown-state-space setting is at least $0.032$. This is above the value $0.0298$ listed for it in Table 2, and above the $0.0311$ of the Average Prior scheme.
--
--   **Formalization Note** The exponent $2\hat\lambda-1$ is written as `2 * 0.8 - 1`; all reports in this instance lie strictly in $(0,1)$, so the formula is evaluated away from its $0/0$ boundary cases.
-- source:
--   arXiv:2604.24517v2, eq. (7) and Table 2, pp. 12-13 (Kong et al. (2024) aggregator, lambda = 0.8, listed worst-case regret 0.0298)

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg
theorem binRegret_kong08_ge :
    (32 : ℝ) / 1000 ≤ binRegret (fun x₁ x₂ =>
        (1 - (x₁ + x₂) / 2) ^ (2 * (0.8:ℝ) - 1) * x₁ * x₂ /
        ((1 - (x₁ + x₂) / 2) ^ (2 * (0.8:ℝ) - 1) * x₁ * x₂ +
          ((x₁ + x₂) / 2) ^ (2 * (0.8:ℝ) - 1) * (1 - x₁) * (1 - x₂)))
      (1/4) 1 (5/8) (1/4) 1 (1/4) 1 := by sorry
end PriorAgnosticAgg
