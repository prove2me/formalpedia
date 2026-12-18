-- Prove2me | Theorems.hex_4f.hex_52.Thm_PriorAgnosticAgg_regret_eq_sq_dist_informed2
-- name    : PriorAgnosticAgg.regret_eq_sq_dist_informed2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:31:48.757511+00:00
-- url     : https://prove2.me/theorems/4f522818-8ca0-5f54-9eee-76e97f9b852d
-- title:
--   Eq. (8): Blackwell-ordered regret is the squared distance to the more informed forecast
-- statement:
--   This is Eq. (8) in the proof of Corollary 4.1.
--
--   Fix a state space $\Theta=\{\theta_1\le\theta_2\}\subset[0,1]$ and an information structure $\pi$ in which two experts observe signals $s_1,s_2$ and report $x_i=\mathbb E[\theta\mid s_i]$. Suppose expert 2 is the more informed expert in the Blackwell sense: given $s_2$, the signal $s_1$ carries no further information about the state, so that
--   $$\Pr[\theta=\theta_2\mid s_1,s_2]=\Pr[\theta=\theta_2\mid s_2]\quad\text{almost surely}.$$
--   Then for every aggregation function $f:[0,1]^2\to[0,1]$ (Borel measurable), the regret of $f$ against the omniscient Bayesian aggregator equals the mean squared distance from $f$ to the more informed forecast:
--   $$L(f\mid\Theta,\pi)=\mathbb E\big[(f(x_1,x_2)-x_2)^2\big].$$
--
--   The identity says that, for Blackwell-ordered structures, the regret depends only on the joint law of the two forecasts and not on the state values. The paper uses this to reduce the unknown-state problem to the known-state problem of Arieli et al. (2018).
--
--   **Formalization Note** The sufficiency hypothesis is stated as almost-sure equality of the conditional expectations of the indicator $1\{\theta=\theta_2\}$ given $\sigma(s_1,s_2)$ and given $\sigma(s_2)$, which is the expert-2 disjunct of `IsBlackwellOrdered`. Regret is `regret f I` from the mission's `Instance` definition.
-- source:
--   arXiv:2604.24517v2, proof of Corollary 4.1 (upper bound), Eq. (8), p. 18

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses

universe u
open MeasureTheory

namespace PriorAgnosticAgg
theorem regret_eq_sq_dist_informed2 (f : ℝ → ℝ → ℝ) (hf : IsAggFn f)
    (hfm : Measurable (Function.uncurry f)) (I : Instance.{u})
    (h₂ : condExp I.sigma₁₂ I.law I.highInd =ᵐ[I.law] condExp I.sigma₂ I.law I.highInd) :
    regret f I = ∫ p, (f (I.report₁ p) (I.report₂ p) - I.report₂ p) ^ 2 ∂I.law := by sorry
end PriorAgnosticAgg
