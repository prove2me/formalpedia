-- Prove2me | Theorems.hex_61.hex_29.Thm_PriorAgnosticAgg_cross_term_zero
-- name    : PriorAgnosticAgg.cross_term_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:54:29.288488+00:00
-- url     : https://prove2.me/theorems/61290b7c-f9b7-5de2-ac1c-2616a0a1fb87
-- title:
--   The cross term in the proof of Lemma 2.1 vanishes
-- statement:
--   Let $(\Theta,\pi)$ be any instance: a state space $\{\theta_1\le\theta_2\}\subset[0,1]$, arbitrary signal spaces, and an arbitrary information structure. Let $x_i=\mathbb E[\theta\mid s_i]$ be the reports and $f^{\mathrm{Bayes}}=\mathbb E[\theta\mid s_1,s_2]$ the omniscient forecast. Then for every Borel aggregation function $f:[0,1]^2\to[0,1]$,
--   $$\mathbb E\Big[\big(f(x_1,x_2)-f^{\mathrm{Bayes}}\big)\big(f^{\mathrm{Bayes}}-\theta\big)\Big]=0 .$$
--
--   This is the key step in the proof of Lemma 2.1 (Appendix A). The difference $f(x(s))-f^{\mathrm{Bayes}}(x(s))$ is a function of the signal profile $s$, and $\mathbb E[f^{\mathrm{Bayes}}-\theta\mid s]=0$ by Eqn. (11). Hence the cross term vanishes, and the regret reduces to the mean squared distance from the omniscient forecast. Since $\mathbb E[\omega\mid\theta]=\theta$ for $\omega\sim\mathrm{Bern}(\theta)$, the same holds with $\theta$ replaced by the outcome $\omega$.
-- source:
--   arXiv:2604.24517v2, Appendix A, proof of Lemma 2.1, p. 27 (the cross term equals 0, using Eqn. (11))

import Mathlib
import Definitions.hex_cd.hex_d0.Def_PriorAgnosticAgg_Instance

universe u

namespace PriorAgnosticAgg
open MeasureTheory
theorem cross_term_zero (f : ℝ → ℝ → ℝ) (hf : IsAggFn f) (hfm : Measurable (Function.uncurry f))
    (I : Instance.{u}) :
    ∫ p, (f (I.report₁ p) (I.report₂ p) - I.bayes p) * (I.bayes p - I.theta p) ∂I.law = 0 := by sorry
end PriorAgnosticAgg
