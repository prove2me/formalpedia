-- Prove2me | Theorems.hex_83.hex_3c.Thm_PriorAgnosticAgg_regret_CI_eq_bilinear
-- name    : PriorAgnosticAgg.regret_CI_eq_bilinear
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:25:15.868517+00:00
-- url     : https://prove2.me/theorems/833c5b2f-0ac0-55d7-8ab0-92f5ef08cc99
-- title:
--   Under conditional independence the regret is a bilinear form in the posterior laws
-- statement:
--   Let $(\Theta,\pi)$ be an instance with $\Theta=\{\theta_1\le\theta_2\}$ and a conditionally independent information structure, with prior $\lambda=\Pr[\theta=\theta_2]\in(0,1)$; the signal spaces are arbitrary. Write $\Delta=\theta_2-\theta_1$. For $i=1,2$ let
--   $$p_i=\Pr[\theta=\theta_2\mid s_i]$$
--   be expert $i$'s posterior of the high state, and let $P_i$ be its law. For every Borel measurable aggregation function $f$,
--   $$L(f\mid\Theta,\pi)=\int\!\!\int\Phi_\lambda(p_1,p_2)\,P_2(dp_2)\,P_1(dp_1),$$
--   where
--   $$\Phi_\lambda(p_1,p_2)=\Big(\frac{p_1p_2}{\lambda}+\frac{(1-p_1)(1-p_2)}{1-\lambda}\Big)\Big(f(\theta_1+\Delta p_1,\theta_1+\Delta p_2)-\theta_1-\Delta\,\frac{p_1p_2/\lambda}{p_1p_2/\lambda+(1-p_1)(1-p_2)/(1-\lambda)}\Big)^2 .$$
--
--   This is the display in the proof of Lemma 3.3 (p. 11): the regret is a bilinear function $B_\lambda(f\mid P_1,P_2)$ of the two marginal posterior laws. Combined with the two-point reduction over mean-$\lambda$ laws, it yields the reduction to binary signals.
--
--   **Formalization Note** The posterior $p_i$ is the conditional expectation of the high-state indicator given $\sigma(s_i)$, $P_i$ is its push-forward under $\pi$, and $\Phi_\lambda$ is the mission's `Phi` (written in the original state space; its first factor is the density of the joint law of $(p_1,p_2)$ relative to $P_1\otimes P_2$).
-- source:
--   arXiv:2604.24517v2, proof of Lemma 3.3, p. 11 (display L(f|Theta,pi) = Delta^2 B_lambda2(f^dagger|P1,P2) = int int Phi_lambda2(p1,p2) P1(dp1) P2(dp2))

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_70.hex_19.Def_PriorAgnosticAgg_Phi

universe u
open MeasureTheory Set

namespace PriorAgnosticAgg
theorem regret_CI_eq_bilinear (f : ℝ → ℝ → ℝ) (hf : IsAggFn f)
    (hfm : Measurable (Function.uncurry f)) (I : Instance.{u}) (hCI : I.IsCI)
    (hlam0 : 0 < I.law.real {p | p.1 = true}) (hlam1 : I.law.real {p | p.1 = true} < 1) :
    regret f I = ∫ p₁, ∫ p₂, Phi f I.θ₁ I.θ₂ (I.law.real {p | p.1 = true}) p₁ p₂
      ∂(I.law.map (condExp I.sigma₂ I.law I.highInd)) ∂(I.law.map (condExp I.sigma₁ I.law I.highInd)) := by sorry
end PriorAgnosticAgg
