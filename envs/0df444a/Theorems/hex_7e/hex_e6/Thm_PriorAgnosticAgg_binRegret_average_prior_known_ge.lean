-- Prove2me | Theorems.hex_7e.hex_e6.Thm_PriorAgnosticAgg_binRegret_average_prior_known_ge
-- name    : PriorAgnosticAgg.binRegret_average_prior_known_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:49:22.775359+00:00
-- url     : https://prove2.me/theorems/7ee613ed-a61f-531a-8232-bad2340bf11f
-- title:
--   Average Prior has regret above $0.02599$ even with known states $\{0,1\}$
-- statement:
--   The Average Prior scheme of Arieli et al. (2018) outputs $g\big(\tfrac{x_1+x_2}{2},x_1,x_2\big)$, where
--   $$g(\mu,x_1,x_2)=\frac{x_1x_2(1-\mu)}{x_1x_2(1-\mu)+(1-x_1)(1-x_2)\mu}.$$
--
--   Take the known binary state space $\{0,1\}$ with prior $\Pr[\theta=1]=\tfrac{22}{25}$. The experts have conditionally independent binary signals:
--   1. expert 1 has $\Pr[s_1=1\mid 0]=0$ and $\Pr[s_1=1\mid 1]=\tfrac{953}{1000}$, so $s_1=1$ reveals $\theta=1$;
--   2. expert 2's signal is uninformative, with $\Pr[s_2=1\mid\theta]=1$ for both states, so expert 2 always reports the prior mean.
--
--   On this structure the regret of the Average Prior scheme satisfies
--   $$L(f\mid\{0,1\},\pi)\ \ge\ 0.02599 .$$
--   This instance shows that the worst-case regret $0.0260$ of the Average Prior scheme in the known-state setting, quoted in Section 1.2, cannot be improved.
-- source:
--   arXiv:2604.24517v2, Section 1.2 (Related Work), p. 4: the average prior scheme of Arieli et al. (2018) achieves worst-case regret 0.0260 in the known {0,1} setting; g(mu,x1,x2) defined on p. 12

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg
theorem binRegret_average_prior_known_ge :
    (2599 : ℝ) / 100000 ≤ binRegret (fun x₁ x₂ => x₁ * x₂ * (1 - (x₁ + x₂) / 2) /
        (x₁ * x₂ * (1 - (x₁ + x₂) / 2) + (1 - x₁) * (1 - x₂) * ((x₁ + x₂) / 2)))
      0 1 (22/25) 0 (953/1000) 1 1 := by sorry
end PriorAgnosticAgg
