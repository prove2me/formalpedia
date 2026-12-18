-- Prove2me | Theorems.hex_a3.hex_cf.Thm_PriorAgnosticAgg_second_moment_informed2
-- name    : PriorAgnosticAgg.second_moment_informed2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:10:48.838636+00:00
-- url     : https://prove2.me/theorems/a3cf04d3-107c-58b7-a409-4c4b2f4b3ba4
-- title:
--   The more informed expert's marginal forecast law has the larger second moment
-- statement:
--   Fix a state space $\Theta=\{\theta_1\le\theta_2\}\subset[0,1]$ and an information structure $\pi$ in which expert 2 is the more informed expert in the Blackwell sense:
--   $$\Pr[\theta=\theta_2\mid s_1,s_2]=\Pr[\theta=\theta_2\mid s_2]\quad\text{almost surely}.$$
--   Let $x_i=\mathbb E[\theta\mid s_i]$ be the reports, and let $P_i$ be expert $i$'s marginal forecast distribution (the law of $x_i$). Then
--   $$\mathbb E\big[(x_1-x_2)^2\big]=\int x^2\,\mathrm dP_2(x)-\int x^2\,\mathrm dP_1(x),$$
--   and in particular
--   $$\int x^2\,\mathrm dP_1(x)\ \le\ \int x^2\,\mathrm dP_2(x).$$
--
--   Since both marginals have the same mean $\mu$ (Bayes plausibility), the more informed expert is the one whose marginal forecast distribution has the larger second moment (equivalently, the larger variance). This is the mechanism behind the remark in Section 5 that an aggregator who knows the marginals can identify the better-informed expert in Blackwell-ordered settings and follow that expert, achieving zero regret.
--
--   **Formalization Note** $P_i$ is `I.reportLaw i`, the pushforward of $\pi$ under the report. The sufficiency hypothesis is the expert-2 disjunct of `IsBlackwellOrdered`.
-- source:
--   arXiv:2604.24517v2, Section 5, p. 19 ('identify the better-informed expert by comparing the informativeness implied by their respective marginal forecast distributions')

import Mathlib
import Definitions.hex_c1.hex_6c.Def_PriorAgnosticAgg_MarginalAgg

universe u
open MeasureTheory

namespace PriorAgnosticAgg
theorem second_moment_informed2 (I : Instance.{u})
    (h₂ : condExp I.sigma₁₂ I.law I.highInd =ᵐ[I.law] condExp I.sigma₂ I.law I.highInd) :
    ∫ p, (I.report₁ p - I.report₂ p) ^ 2 ∂I.law
        = ∫ x, x ^ 2 ∂I.reportLaw₂ - ∫ x, x ^ 2 ∂I.reportLaw₁ ∧
      ∫ x, x ^ 2 ∂I.reportLaw₁ ≤ ∫ x, x ^ 2 ∂I.reportLaw₂ := by sorry
end PriorAgnosticAgg
