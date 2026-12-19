-- Prove2me | Theorems.hex_5f.hex_22.Thm_PriorAgnosticAgg_regret_half_eq
-- name    : PriorAgnosticAgg.regret_half_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T13:17:55.532116+00:00
-- url     : https://prove2.me/theorems/5f228f5c-11c1-5269-a09b-af466fafa710
-- title:
--   Corollary 4.2 upper bound: $E[(1/2-\omega)^2]=1/4$ and $L(1/2\mid\Theta,\pi)\le 1/4$
-- statement:
--   This is the computation behind the upper bound of Corollary 4.2.
--
--   For every $t\in\mathbb R$, the constant forecast $\tfrac12$ has expected squared loss against $\omega\sim\mathrm{Bern}(t)$
--   $$\mathbb E\Big[\big(\tfrac12-\omega\big)^2\Big]=\Pr[\omega=1]\Big(\tfrac12-1\Big)^2+\Pr[\omega=0]\Big(\tfrac12-0\Big)^2=\tfrac14 .$$
--   Consequently, for every instance $(\Theta,\pi)$ (any state space, prior and information structure), the trivial aggregator $f_{\mathrm{triv}}\equiv\tfrac12$ satisfies
--   $$L(f_{\mathrm{triv}}\mid\Theta,\pi)=\tfrac14-\mathbb E_{(\theta,s)\sim\pi,\ \omega\sim\mathrm{Bern}(\theta)}\Big[\big(f^{\mathrm{Bayes}}(x(s))-\omega\big)^2\Big]\ \le\ \tfrac14 .$$
--
--   The identity quantifies the slack in the paper's upper bound $\mathrm{Reg}_\Pi[f_{\mathrm{triv}}]\le\tfrac14$: it is the expected loss of the omniscient aggregator. The bound is approached exactly when the omniscient forecast is nearly perfect, as in the Table 7 instance.
--
--   **Formalization Note** The expected loss against $\mathrm{Bern}(t)$ is the mission's `outcomeLoss y t = t(y-1)^2+(1-t)y^2`.
-- source:
--   arXiv:2604.24517v2, proof of Corollary 4.2, upper bound display, p. 19

import Mathlib
import Definitions.hex_cd.hex_d0.Def_PriorAgnosticAgg_Instance

universe u
open MeasureTheory

namespace PriorAgnosticAgg
theorem regret_half_eq (I : Instance.{u}) :
    (∀ t : ℝ, outcomeLoss (1 / 2) t = 1 / 4) ∧
    regret (fun _ _ => 1 / 2) I = 1 / 4 - ∫ p, outcomeLoss (I.bayes p) (I.theta p) ∂I.law ∧
    regret (fun _ _ => 1 / 2) I ≤ 1 / 4 := by sorry
end PriorAgnosticAgg
