-- Prove2me | Theorems.hex_72.hex_31.Thm_PriorAgnosticAgg_Reg_mono_of_subclass
-- name    : PriorAgnosticAgg.Reg_mono_of_subclass
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:16:41.921818+00:00
-- url     : https://prove2.me/theorems/7231aaae-71ed-5008-9761-5c4d1bb11cf8
-- title:
--   Inclusion argument: worst-case regret is monotone in the class
-- statement:
--   For an aggregation function $f$ and a class $\Pi$ of information structures, let
--   $$\mathrm{Reg}_\Pi[f]=\sup_{\Theta\subset[0,1]^2,\ \pi\in\Pi}L(f\mid\Theta,\pi)$$
--   be its worst-case regret, where the supremum ranges over all binary state spaces $\Theta=\{\theta_1\le\theta_2\}$, all priors and all structures in $\Pi$. Then:
--   1. worst-case regret is monotone in the class: if $\Pi\subseteq\Pi'$, then $\mathrm{Reg}_\Pi[f]\le\mathrm{Reg}_{\Pi'}[f]$;
--   2. in particular, restricting the adversary to the known state space $\Theta=\{0,1\}$ can only lower the worst-case regret:
--   $$\sup_{\pi\in\Pi}L\big(f\mid\{0,1\},\pi\big)\ \le\ \mathrm{Reg}_\Pi[f].$$
--
--   This is the inclusion argument the paper uses repeatedly (the lower-bound discussion of Section 3.2, and the lower bounds of Corollaries 4.1 and 4.2). The unknown-state model contains the known-$\{0,1\}$ model of Arieli et al. (2018), so every lower bound proved there carries over.
--
--   **Formalization Note** A class is a predicate on the mission's `Instance` structure, and `Reg f P` is the supremum in `EReal`. The known-$\{0,1\}$ subclass is the predicate $P(I)\wedge\theta_1=0\wedge\theta_2=1$.
-- source:
--   arXiv:2604.24517v2, Section 3.2 'Lower bound analysis' p. 13; proofs of Corollary 4.1 (lower bound, p. 18) and Corollary 4.2 (lower bound, p. 19)

import Mathlib
import Definitions.hex_cd.hex_d0.Def_PriorAgnosticAgg_Instance

universe u

namespace PriorAgnosticAgg
theorem Reg_mono_of_subclass (f : ℝ → ℝ → ℝ) (P Q : Instance.{u} → Prop)
    (h : ∀ I, P I → Q I) :
    Reg f P ≤ Reg f Q ∧ Reg f (fun I => P I ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) ≤ Reg f P := by sorry
end PriorAgnosticAgg
