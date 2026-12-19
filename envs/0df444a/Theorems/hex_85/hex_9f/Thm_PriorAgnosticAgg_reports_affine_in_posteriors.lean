-- Prove2me | Theorems.hex_85.hex_9f.Thm_PriorAgnosticAgg_reports_affine_in_posteriors
-- name    : PriorAgnosticAgg.reports_affine_in_posteriors
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:47:28.301819+00:00
-- url     : https://prove2.me/theorems/859ffab9-2b90-5070-9b18-01d0fbc7a318
-- title:
--   Eqs. (2)-(3): $x_i=\theta_1+\Delta p_i$ and $f^{\mathrm{Bayes}}=\theta_1+\Delta p_{12}$
-- statement:
--   These are Eqs. (2) and (3) in the proof of Lemma 3.3.
--
--   Fix a state space $\Theta=\{\theta_1\le\theta_2\}\subset[0,1]$, write $\Delta=\theta_2-\theta_1$, and let $\delta=1\{\theta=\theta_2\}$, so that $\theta=\theta_1+\Delta\,\delta$. For an arbitrary information structure $\pi$ define the posterior probabilities of the high state
--   $$p_i(s_i)=\Pr_\pi[\delta=1\mid s_i]\quad(i=1,2),\qquad p_{12}(s_1,s_2)=\Pr_\pi[\delta=1\mid s_1,s_2].$$
--   Then, almost surely,
--   $$x_i(s_i)=\mathbb E[\theta\mid s_i]=\theta_1+\Delta\,p_i(s_i)\quad(i=1,2),\tag{2}$$
--   $$f^{\mathrm{Bayes}}(x_1(s_1),x_2(s_2))=\mathbb E[\theta\mid s_1,s_2]=\theta_1+\Delta\,p_{12}(s_1,s_2).\tag{3}$$
--
--   These identities let the paper transport any instance on $\{\theta_1,\theta_2\}$ to an instance on the normalized state space $\{0,1\}$, with regret scaled by $\Delta^2$.
--
--   **Formalization Note** $p_i$ and $p_{12}$ are the conditional expectations of the indicator `I.highInd` of the high state with respect to $\sigma(s_i)$ and $\sigma(s_1,s_2)$. The identities hold `I.law`-almost everywhere and need no assumption on $\Delta$.
-- source:
--   arXiv:2604.24517v2, proof of Lemma 3.3, Eqs. (2) and (3), p. 10

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses

universe u
open MeasureTheory

namespace PriorAgnosticAgg
theorem reports_affine_in_posteriors (I : Instance.{u}) :
    I.report₁ =ᵐ[I.law] (fun p => I.θ₁ + (I.θ₂ - I.θ₁) * condExp I.sigma₁ I.law I.highInd p) ∧
    I.report₂ =ᵐ[I.law] (fun p => I.θ₁ + (I.θ₂ - I.θ₁) * condExp I.sigma₂ I.law I.highInd p) ∧
    I.bayes =ᵐ[I.law] (fun p => I.θ₁ + (I.θ₂ - I.θ₁) * condExp I.sigma₁₂ I.law I.highInd p) := by sorry
end PriorAgnosticAgg
