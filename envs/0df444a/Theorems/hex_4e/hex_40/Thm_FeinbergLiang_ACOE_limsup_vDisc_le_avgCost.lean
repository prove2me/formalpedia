-- Prove2me | Theorems.hex_4e.hex_40.Thm_FeinbergLiang_ACOE_limsup_vDisc_le_avgCost
-- name    : FeinbergLiang.ACOE.limsup_vDisc_le_avgCost
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:16:20.709054+00:00
-- url     : https://prove2.me/theorems/4e409627-7eab-48ee-b1ac-14388eaf2003
-- title:
--   Abelian bound: discounted values versus average cost
-- statement:
--   Let $M$ be an MDP with nonnegative measurable cost, $\pi$ any policy and $x$ a state. Then
--
--   $$\limsup_{\alpha\uparrow1}(1-\alpha)v^\pi_\alpha(x)\le w^\pi(x),$$
--
--   and consequently $\underline w=\liminf_{\alpha\uparrow1}(1-\alpha)m_\alpha\le w^\pi(x)$, where $m_\alpha=\inf_y v_\alpha(y)$.
--
--   This Abelian inequality is the elementary half of the relation between discounted and average costs used in Feinberg et al. (2012) and Feinberg–Liang (2022, (2.4), (3.2)).
-- source:
--   Abelian theorem (e.g. Sennott 1999, Thm A.4.2); Feinberg–Liang 2022, (2.4) (Feinberg–Liang 2022, On the optimality equation for average cost MDPs and its validity for inventory control, Ann. Oper. Res. 317, https://arxiv.org/abs/1609.08252)

import Mathlib
import Definitions.hex_19.hex_c7.Def_FeinbergLiang_ACOE_MDP
import Definitions.hex_4c.hex_59.Def_FeinbergLiang_ACOE_Inventory
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace FeinbergLiang.ACOE

theorem limsup_vDisc_le_avgCost {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (M : MDP X A) (hc : Measurable (Function.uncurry M.cost)) (π : Policy X A) (x : X) :
    limsup (fun α : ℝ => ENNReal.ofReal (1 - α) * vDisc M π α x) (𝓝[<] 1) ≤ avgCost M π x ∧
    wLower M ≤ avgCost M π x := by sorry

end FeinbergLiang.ACOE
