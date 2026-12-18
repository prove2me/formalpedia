-- Prove2me | Theorems.hex_5a.hex_57.Thm_PriorAgnosticAgg_regretM_known01_CI_zero
-- name    : PriorAgnosticAgg.regretM_known01_CI_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:31:29.579135+00:00
-- url     : https://prove2.me/theorems/5a573e1a-8154-5015-ac20-3ceb89e94890
-- title:
--   Known state space $\{0,1\}$, conditional independence and known marginals give zero regret
-- statement:
--   Consider an aggregator that knows the two experts' marginal forecast distributions $P_1,P_2$. It reads off the prior mean $\hat\mu=\int x\,dP_1(x)$ (Bayes plausibility) and outputs the Bayesian combination
--   $$g(\hat\mu,x_1,x_2)=\frac{x_1x_2(1-\hat\mu)}{x_1x_2(1-\hat\mu)+(1-x_1)(1-x_2)\hat\mu},$$
--   with the convention that it outputs $1$ when $\hat\mu\ge1$.
--
--   Let $(\Theta,\pi)$ be any instance whose state space is the fixed set $\Theta=\{0,1\}$ and whose information structure is conditionally independent. The signal spaces and the prior are arbitrary, including degenerate priors. Then
--   $$L\big(g(\hat\mu,\cdot,\cdot)\mid\Theta,\pi\big)=0 .$$
--
--   This makes precise the remark at the beginning of Section 5. With a fixed and known state space $\{0,1\}$, each expert's marginal forecast distribution satisfies Bayes plausibility, so it reveals the prior mean. Under conditional independence the omniscient forecast depends on the information structure only through this prior mean (Eqn. (1)). Knowing the marginals therefore makes the aggregation problem trivial. This contrasts with Theorem 5.1: when the state space is unknown, knowing the marginals does not lower the minimax regret below $\frac{5\sqrt5-11}{8}$.
--
--   **Formalization Note** The instance has arbitrary measurable signal spaces. The reports and the omniscient forecast are conditional expectations, and the regret is the Bochner integral from Section 2.
-- source:
--   arXiv:2604.24517v2, Section 5 (introductory discussion), p. 19: 'in the setting of conditionally independent information structures with a fixed and known {0,1} state space, knowing the marginal prediction distribution will also make the problem trivial' (Bayes plausibility; Eqn. (1), p. 9)

import Mathlib
import Definitions.hex_c1.hex_6c.Def_PriorAgnosticAgg_MarginalAgg

universe u

namespace PriorAgnosticAgg
theorem regretM_known01_CI_zero (I : Instance.{u}) (h₁ : I.θ₁ = 0) (h₂ : I.θ₂ = 1)
    (hCI : I.IsCI) :
    regretM (fun P₁ _ x₁ x₂ =>
        if 1 ≤ ∫ x, x ∂P₁ then 1 else
          x₁ * x₂ * (1 - ∫ x, x ∂P₁) /
            (x₁ * x₂ * (1 - ∫ x, x ∂P₁) + (1 - x₁) * (1 - x₂) * ∫ x, x ∂P₁)) I = 0 := by sorry
end PriorAgnosticAgg
