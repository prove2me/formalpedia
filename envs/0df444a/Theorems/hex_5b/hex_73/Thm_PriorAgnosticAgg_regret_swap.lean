-- Prove2me | Theorems.hex_5b.hex_73.Thm_PriorAgnosticAgg_regret_swap
-- name    : PriorAgnosticAgg.regret_swap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:01:19.701943+00:00
-- url     : https://prove2.me/theorems/5b733455-60da-50f0-8b10-d71275cb04d3
-- title:
--   Regret is invariant under exchanging the experts
-- statement:
--   Let $(\Theta,\pi)$ be any instance and let $\pi^{\rightleftarrows}$ be the instance with the two experts exchanged (same states; expert 1 now sees $s_2$ and expert 2 sees $s_1$). For every aggregation function $f$, let $f^{\rightleftarrows}(x_1,x_2)=f(x_2,x_1)$. Then
--   $$L\big(f^{\rightleftarrows}\mid\Theta,\pi^{\rightleftarrows}\big)=L(f\mid\Theta,\pi).$$
--
--   The experts' reports are exchanged and the omniscient forecast is unchanged, so feeding the exchanged reports to the exchanged rule reproduces the original forecast. No measurability of $f$ is needed.
-- source:
--   arXiv:2604.24517v2, Section 2 (pp. 6-7: instances, reports x_i = E[theta|s_i], f^Bayes, regret L(f|Theta,pi), Reg_Pi[f]); Definition 3.1 (p. 8, symmetric log-odds aggregator f_alpha)

import Mathlib
import Definitions.hex_43.hex_2d.Def_PriorAgnosticAgg_SymInst

universe u
open MeasureTheory Set

namespace PriorAgnosticAgg
theorem regret_swap (f : ℝ → ℝ → ℝ) (I : Instance.{u}) :
    regret (fun x₁ x₂ => f x₂ x₁) (swapInst I) = regret f I := by sorry
end PriorAgnosticAgg
