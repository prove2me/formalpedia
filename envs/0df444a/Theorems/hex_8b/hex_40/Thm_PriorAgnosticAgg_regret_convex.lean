-- Prove2me | Theorems.hex_8b.hex_40.Thm_PriorAgnosticAgg_regret_convex
-- name    : PriorAgnosticAgg.regret_convex
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T14:41:38.507246+00:00
-- url     : https://prove2.me/theorems/8b40d7c3-c90f-511d-9e49-90029a38538d
-- title:
--   Regret is convex in the aggregation function
-- statement:
--   Let $f,g:[0,1]^2\to[0,1]$ be Borel measurable aggregation functions and $t\in[0,1]$. For every state space $\Theta=\{\theta_1\le\theta_2\}\subset[0,1]$ and every information structure $\pi$ (arbitrary signal spaces and correlation),
--   $$L\big(tf+(1-t)g\mid\Theta,\pi\big)\le t\,L(f\mid\Theta,\pi)+(1-t)\,L(g\mid\Theta,\pi).$$
--
--   So the regret is a convex function of the aggregation rule. Together with symmetry of the regret under relabellings of the experts or of the states, convexity implies that averaging an aggregator over such symmetries never increases its worst-case regret. This is the formal reason one may look for a robust aggregator among symmetric rules such as $f_\alpha$.
-- source:
--   arXiv:2604.24517v2, Section 2 (pp. 6-7: regret L(f|Theta,pi) and Reg_Pi[f]) together with Lemma 2.1 (p. 7, regret = E[(f - f^Bayes)^2])

import Mathlib
import Definitions.hex_cd.hex_d0.Def_PriorAgnosticAgg_Instance

universe u
open MeasureTheory Set

namespace PriorAgnosticAgg
theorem regret_convex (f g : ℝ → ℝ → ℝ) (hf : IsAggFn f) (hg : IsAggFn g)
    (hfm : Measurable (Function.uncurry f)) (hgm : Measurable (Function.uncurry g))
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (I : Instance.{u}) :
    regret (fun x₁ x₂ => t * f x₁ x₂ + (1 - t) * g x₁ x₂) I ≤ t * regret f I + (1 - t) * regret g I := by sorry
end PriorAgnosticAgg
