-- Prove2me | Theorems.hex_4c.hex_6f.Thm_FeinbergLiang_ACOE_inventory_discounted_structure
-- name    : FeinbergLiang.ACOE.inventory_discounted_structure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:16:51.068047+00:00
-- url     : https://prove2.me/theorems/4c6f4f56-309c-519a-ac71-c6ac25e05cb5
-- title:
--   Discounted inventory problem: finite continuous K-convex value and an optimal (s,S) policy
-- statement:
--   Let $\beta\in[0,1)$ with $\beta>\alpha^*$. Throughout, $L(y)=\mathbb E[h(y-D)]$ and the inventory cost is $c(x,a)=K\,\mathbb 1_{\{a>0\}}+\bar c a+L(x+a)$; the transition law $q(\cdot\mid x,a)$ is the law of $x+a-D$. The optimal discounted value $v_\beta$ (infimum over all policies) is finite, continuous and $K$-convex, satisfies
--
--   $$v_\beta(x)\le c(x,a)+\beta\int v_\beta\,dq(\cdot\mid x,a)\quad(x\in\mathbb R,\ a\ge0),$$
--
--   and some $(s,S)$ policy with $s\le S$ is optimal for the discount factor $\beta$.
--
--   This collects the facts on discounted costs used in §4 of the paper ((4.2), Theorem 4.3, continuity of $v_\alpha$, $K$-convexity).
-- source:
--   Feinberg–Liang 2022, (4.2), Theorem 4.3, p. 577; Feinberg–Lewis 2015 Lemma 6.8 (Feinberg–Liang 2022, On the optimality equation for average cost MDPs and its validity for inventory control, Ann. Oper. Res. 317, https://arxiv.org/abs/1609.08252)

import Mathlib
import Definitions.hex_19.hex_c7.Def_FeinbergLiang_ACOE_MDP
import Definitions.hex_4c.hex_59.Def_FeinbergLiang_ACOE_Inventory
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace FeinbergLiang.ACOE

theorem inventory_discounted_structure (D : InventoryData) (β : ℝ) (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hβs : alphaStar D < (β : EReal)) :
    (∀ x, vOpt (inventoryMDP D) β x ≠ ⊤) ∧
    Continuous (fun x => (vOpt (inventoryMDP D) β x).toReal) ∧
    KConvex D.K (fun x => (vOpt (inventoryMDP D) β x).toReal) ∧
    (∀ x (a : ℝ≥0), vOpt (inventoryMDP D) β x ≤ (inventoryMDP D).cost x a +
        ENNReal.ofReal β * ∫⁻ y, vOpt (inventoryMDP D) β y ∂((inventoryMDP D).q (x, a))) ∧
    ∃ s S : ℝ, s ≤ S ∧
      IsDiscOptimal (inventoryMDP D)
        (Policy.ofStationary (sSPolicy s S) (measurable_sSPolicy s S)) β := by sorry

end FeinbergLiang.ACOE
