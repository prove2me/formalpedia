-- Prove2me | Theorems.hex_98.hex_0d.Thm_PriorAgnosticAgg_regret_flip
-- name    : PriorAgnosticAgg.regret_flip
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:01:23.389481+00:00
-- url     : https://prove2.me/theorems/980d8687-4115-50f4-a664-f08106763ff1
-- title:
--   Regret is invariant under mirroring the states $\theta\mapsto1-\theta$
-- statement:
--   Let $(\Theta,\pi)$ be any instance with $\Theta=\{\theta_1\le\theta_2\}$ and let $\pi^{*}$ be the mirrored instance: state space $\{1-\theta_2\le1-\theta_1\}$, the same signals, and state $1-\theta$ in place of $\theta$. For every aggregation function $f$ let $f^{*}(x_1,x_2)=1-f(1-x_1,1-x_2)$ be its dual. Then
--   $$L\big(f^{*}\mid\Theta^{*},\pi^{*}\big)=L(f\mid\Theta,\pi).$$
--
--   Mirroring the states turns every report $x_i$ into $1-x_i$ and the omniscient forecast $f^{\mathrm{Bayes}}$ into $1-f^{\mathrm{Bayes}}$. The squared loss is invariant under $(y,\omega)\mapsto(1-y,1-\omega)$, so the regret is unchanged.
-- source:
--   arXiv:2604.24517v2, Section 2 (pp. 6-7: instances, reports x_i = E[theta|s_i], f^Bayes, regret L(f|Theta,pi), Reg_Pi[f]); Definition 3.1 (p. 8, symmetric log-odds aggregator f_alpha)

import Mathlib
import Definitions.hex_43.hex_2d.Def_PriorAgnosticAgg_SymInst

universe u
open MeasureTheory Set

namespace PriorAgnosticAgg
theorem regret_flip (f : ℝ → ℝ → ℝ) (I : Instance.{u}) :
    regret (fun x₁ x₂ => 1 - f (1 - x₁) (1 - x₂)) (flipInst I) = regret f I := by sorry
end PriorAgnosticAgg
