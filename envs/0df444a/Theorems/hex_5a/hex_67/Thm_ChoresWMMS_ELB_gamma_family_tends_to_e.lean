-- Prove2me | Theorems.hex_5a.hex_67.Thm_ChoresWMMS_ELB_gamma_family_tends_to_e
-- name    : ChoresWMMS.ELB.gamma_family_tends_to_e
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:16:43.559523+00:00
-- url     : https://prove2.me/theorems/5a679fe9-acb2-5d10-8513-add9eb0afa17
-- title:
--   $\gamma(I_{t,t^2})\to e$: the lower-bound family is asymptotically tight
-- statement:
--   The optimal WMMS factors of the lower-bound family converge to $e$.
--
--   For an instance $I$ let $\gamma(I)=\inf\{\beta:\ I\text{ admits a }\beta\text{-WMMS allocation}\}$ be its optimal WMMS approximation factor. For the lower-bound instances $I_{t,K}$ of Section 5 with $K=t^2$,
--   $$
--   \lim_{t\to\infty}\gamma(I_{t,t^2})\;=\;e .
--   $$
--   Explicitly: for every $\varepsilon>0$ there is $T$ such that $|\gamma(I_{t,t^2})-e|<\varepsilon$ for all $t\ge T$.
--
--   The lower half of this limit gives the lower bound $e$ of Theorem 5.1. The upper half is the remark in the conclusion that the constructed family itself admits allocations whose factors converge to $e$, so the construction cannot yield a lower bound stronger than $e$.
--
--   **Formalization Note** $\gamma$ is written as `sInf {β | ∃ A, IsApproxWMMS (inst t (t^2)) β A}`. The hypothesis `[NeZero (t ^ 2)]` (automatic for $t\ge1$) is needed for the WMMS of `inst t (t^2)` to be defined.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Theorem 5.2 / eq. (22) with K = t^2, p. 11 ('both endpoints of Equation (22) converge to e'), and Section 6, p. 15: 'As shown in Section 5, the constructed family itself admits allocations whose factors converge to e, so this construction cannot yield a stronger bound.'

import Definitions.hex_7f.hex_01.Def_ChoresWMMS_ELowerBound
import Mathlib.Analysis.SpecialFunctions.Exp

namespace ChoresWMMS.ELB

theorem gamma_family_tends_to_e (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ∀ [NeZero (t ^ 2)],
      |sInf {β : ℝ | ∃ A : Node (t ^ 2) → Node (t ^ 2), IsApproxWMMS (inst t (t ^ 2)) β A}
        - Real.exp 1| < ε := by sorry

end ChoresWMMS.ELB
