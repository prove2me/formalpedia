-- Prove2me | Theorems.hex_d1.hex_20.Thm_FeinbergLiang_ACOE_inventory_basic
-- name    : FeinbergLiang.ACOE.inventory_basic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:16:44.807056+00:00
-- url     : https://prove2.me/theorems/d120785d-487e-590f-b41a-60707ac3eb6b
-- title:
--   Basic facts on the inventory model
-- statement:
--   For the inventory model of the mission: Throughout, $L(y)=\mathbb E[h(y-D)]$ and the inventory cost is $c(x,a)=K\,\mathbb 1_{\{a>0\}}+\bar c a+L(x+a)$; the transition law $q(\cdot\mid x,a)$ is the law of $x+a-D$.
--
--   1. the cost $(x,a)\mapsto c(x,a)$ is measurable;
--   2. $\int f\,dq(\cdot\mid x,a)=\mathbb E f(x+a-D)$ for measurable $f\ge0$;
--   3. $L$ is continuous, convex, nonnegative and $L(y)\to\infty$ as $|y|\to\infty$;
--   4. $\mathbb E[D]<\infty$;
--   5. for every $\beta>\alpha^*$,
--
--   $$(1-\beta)\bar c\,s+L(s)\to+\infty\quad (s\to-\infty).$$
--
--   Item 5 is the role of $\alpha^*=1+\lim_{x\to-\infty}h(x)/(\bar cx)$: for $\beta>\alpha^*$ backordering cost grows faster than the discounted saving from postponing orders.
-- source:
--   Feinberg–Liang 2022, §4, pp. 575–577 (model, (4.1), (4.7)); Feinberg–Liang 2017a, (4.1) (Feinberg–Liang 2022, On the optimality equation for average cost MDPs and its validity for inventory control, Ann. Oper. Res. 317, https://arxiv.org/abs/1609.08252)

import Mathlib
import Definitions.hex_19.hex_c7.Def_FeinbergLiang_ACOE_MDP
import Definitions.hex_4c.hex_59.Def_FeinbergLiang_ACOE_Inventory
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace FeinbergLiang.ACOE

theorem inventory_basic (D : InventoryData) :
    Measurable (Function.uncurry (inventoryMDP D).cost) ∧
    (∀ (x : ℝ) (a : ℝ≥0) (f : ℝ → ℝ≥0∞), Measurable f →
      ∫⁻ y, f y ∂((inventoryMDP D).q (x, a)) = ∫⁻ d, f (x + a - d) ∂D.μ) ∧
    Continuous (fun y => ∫ d, D.h (y - d) ∂D.μ) ∧
    ConvexOn ℝ Set.univ (fun y => ∫ d, D.h (y - d) ∂D.μ) ∧
    (∀ y, 0 ≤ ∫ d, D.h (y - d) ∂D.μ) ∧
    Tendsto (fun y => ∫ d, D.h (y - d) ∂D.μ) (cocompact ℝ) atTop ∧
    Integrable (fun d : ℝ => d) D.μ ∧
    (∀ β : ℝ, alphaStar D < (β : EReal) →
      Tendsto (fun s => (1 - β) * D.cbar * s + ∫ d, D.h (s - d) ∂D.μ) atBot atTop) := by sorry

end FeinbergLiang.ACOE
