-- Prove2me | Theorems.hex_9b.hex_34.Thm_FeinbergLiang_ACOE_inventory_valueIter_fixedPoint
-- name    : FeinbergLiang.ACOE.inventory_valueIter_fixedPoint
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:16:50.111508+00:00
-- url     : https://prove2.me/theorems/9b34434d-3d1b-5613-9665-47da14709fb4
-- title:
--   Value iteration for the discounted inventory problem converges to a K-convex fixed point
-- statement:
--   Fix $\beta\in[0,1)$. Throughout, $L(y)=\mathbb E[h(y-D)]$ and the inventory cost is $c(x,a)=K\,\mathbb 1_{\{a>0\}}+\bar c a+L(x+a)$; the transition law $q(\cdot\mid x,a)$ is the law of $x+a-D$. There are measurable $W_N:\mathbb R\to[0,\infty]$ with $W_0=0$ and
--
--   $$W_{N+1}(x)\le c(x,a)+\beta\,\mathbb E\,W_N(x+a-D)\quad(x\in\mathbb R,\ a\ge0),$$
--
--   and a function $V:\mathbb R\to[0,\infty)$ with $V\le\sup_N W_N$, which is measurable, lower semicontinuous, finite, $K$-convex, and solves the discounted optimality equation with attained minimum:
--
--   $$V(x)=\min_{a\ge0}\big[c(x,a)+\beta\,\mathbb E\,V(x+a-D)\big].$$
--
--   In Feinberg–Liang 2022 this is part of the cited results (4.2) and the $K$-convexity of $v_\alpha$ (Feinberg–Lewis 2015, Lemma 6.8).
-- source:
--   Feinberg–Liang 2022, (4.2)–(4.3), p. 576; Feinberg–Lewis 2015 (arXiv:1507.05125) Lemma 6.8; Feinberg–Liang 2017a Thm 4.4 (Feinberg–Liang 2022, On the optimality equation for average cost MDPs and its validity for inventory control, Ann. Oper. Res. 317, https://arxiv.org/abs/1609.08252)

import Mathlib
import Definitions.hex_19.hex_c7.Def_FeinbergLiang_ACOE_MDP
import Definitions.hex_4c.hex_59.Def_FeinbergLiang_ACOE_Inventory
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace FeinbergLiang.ACOE

theorem inventory_valueIter_fixedPoint (D : InventoryData) (β : ℝ) (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    ∃ (W : ℕ → ℝ → ℝ≥0∞) (V : ℝ → ℝ≥0∞),
      (∀ N, Measurable (W N)) ∧ (∀ x, W 0 x = 0) ∧
      (∀ N x (a : ℝ≥0), W (N + 1) x ≤ (inventoryMDP D).cost x a +
          ENNReal.ofReal β * ∫⁻ y, W N y ∂((inventoryMDP D).q (x, a))) ∧
      (∀ x, V x ≤ ⨆ N, W N x) ∧
      Measurable V ∧ LowerSemicontinuous V ∧ (∀ x, V x ≠ ⊤) ∧
      KConvex D.K (fun x => (V x).toReal) ∧
      (∀ x (a : ℝ≥0), V x ≤ (inventoryMDP D).cost x a +
          ENNReal.ofReal β * ∫⁻ y, V y ∂((inventoryMDP D).q (x, a))) ∧
      (∀ x, ∃ a : ℝ≥0, V x = (inventoryMDP D).cost x a +
          ENNReal.ofReal β * ∫⁻ y, V y ∂((inventoryMDP D).q (x, a))) := by sorry

end FeinbergLiang.ACOE
