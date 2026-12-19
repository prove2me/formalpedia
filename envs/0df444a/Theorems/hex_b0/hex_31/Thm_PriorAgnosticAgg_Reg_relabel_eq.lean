-- Prove2me | Theorems.hex_b0.hex_31.Thm_PriorAgnosticAgg_Reg_relabel_eq
-- name    : PriorAgnosticAgg.Reg_relabel_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:01:21.645471+00:00
-- url     : https://prove2.me/theorems/b031058a-b490-5680-b230-43e878921747
-- title:
--   Worst-case regret is invariant under relabelling experts and states
-- statement:
--   Let $\Pi$ be any class of instances closed under exchanging the experts and under mirroring the states. For every aggregation function $f$,
--   $$\mathrm{Reg}_\Pi\big[f^{\rightleftarrows}\big]=\mathrm{Reg}_\Pi[f],\qquad \mathrm{Reg}_\Pi\big[f^{*}\big]=\mathrm{Reg}_\Pi[f],$$
--   where $f^{\rightleftarrows}(x_1,x_2)=f(x_2,x_1)$ and $f^{*}(x_1,x_2)=1-f(1-x_1,1-x_2)$.
--
--   By the closure results this applies to the general, conditionally independent and Blackwell-ordered classes, with or without the state space known to be $\{0,1\}$.
-- source:
--   arXiv:2604.24517v2, Section 2 (pp. 6-7: instances, reports x_i = E[theta|s_i], f^Bayes, regret L(f|Theta,pi), Reg_Pi[f]); Definition 3.1 (p. 8, symmetric log-odds aggregator f_alpha)

import Mathlib
import Definitions.hex_43.hex_2d.Def_PriorAgnosticAgg_SymInst

universe u
open MeasureTheory Set

namespace PriorAgnosticAgg
theorem Reg_relabel_eq (f : ℝ → ℝ → ℝ) (P : Instance.{u} → Prop) (hs : ∀ I, P I → P (swapInst I))
    (hfl : ∀ I, P I → P (flipInst I)) :
    Reg.{u} (fun x₁ x₂ => f x₂ x₁) P = Reg.{u} f P ∧
      Reg.{u} (fun x₁ x₂ => 1 - f (1 - x₁) (1 - x₂)) P = Reg.{u} f P := by sorry
end PriorAgnosticAgg
