-- Prove2me | Theorems.hex_6c.hex_18.Thm_PriorAgnosticAgg_posterior_mean_eq_prior
-- name    : PriorAgnosticAgg.posterior_mean_eq_prior
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T13:08:00.24849+00:00
-- url     : https://prove2.me/theorems/6c188271-4aaf-5620-a8bf-57460c86a41e
-- title:
--   Bayes plausibility of posteriors: $\mathbb E[p_i(s_i)]=\lambda_2$
-- statement:
--   Let $(\Theta,\pi)$ be an instance with $\Theta=\{\theta_1\le\theta_2\}$ and arbitrary signal spaces. Let $\delta=1\{\theta=\theta_2\}$, and let $\lambda_2=\Pr_\pi[\theta=\theta_2]$ be the prior probability of the high state. For each expert $i\in\{1,2\}$ let $p_i(s_i)=\Pr_\pi[\delta=1\mid s_i]$ be the posterior probability of the high state, and $P_i$ its law. Then
--   $$\int_0^1 p\,P_i(\mathrm dp)=\mathbb E[p_i(s_i)]=\Pr[\delta=1]=\lambda_2\qquad(i=1,2).$$
--
--   This is the Bayes plausibility constraint in the proof of Lemma 3.3. It places each posterior law $P_i$ in the convex set $K(\lambda_2)$ of probability measures on $[0,1]$ with mean $\lambda_2$, over which the bilinear regret form is then maximized.
--
--   **Formalization Note** $p_i$ is the conditional expectation of the indicator `I.highInd` given $\sigma(s_i)$, and $\lambda_2$ is the real-valued mass `(I.law {p | p.1 = true}).toReal` of the high-state event.
-- source:
--   arXiv:2604.24517v2, proof of Lemma 3.3, display '∫ p P_i(dp) = E[p_i(s_i)] = Pr[δ = 1] = λ_2', p. 11

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses

universe u
open MeasureTheory

namespace PriorAgnosticAgg
theorem posterior_mean_eq_prior (I : Instance.{u}) :
    ∫ p, condExp I.sigma₁ I.law I.highInd p ∂I.law = (I.law {p | p.1 = true}).toReal ∧
    ∫ p, condExp I.sigma₂ I.law I.highInd p ∂I.law = (I.law {p | p.1 = true}).toReal := by sorry
end PriorAgnosticAgg
