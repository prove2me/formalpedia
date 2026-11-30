-- Prove2me | Theorems.hex_ce.hex_89.Thm_FeinbergLiang_ACOE_vDisc_stationary_le_of_super
-- name    : FeinbergLiang.ACOE.vDisc_stationary_le_of_super
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:16:48.873849+00:00
-- url     : https://prove2.me/theorems/ce89757b-9eb1-5d42-9a7e-17ad50a55962
-- title:
--   Supersolution bound for the discounted cost of a stationary policy
-- statement:
--   Let $M$ be an MDP with nonnegative measurable cost $c$ and kernel $q$, let $\phi:X\to A$ be a measurable stationary policy and $\alpha\ge0$. If a measurable $f:X\to[0,\infty]$ satisfies
--
--   $$c(x,\phi(x))+\alpha\int_X f(y)\,q(dy\mid x,\phi(x))\le f(x)\quad\text{for all }x,$$
--
--   then the expected total discounted cost of $\phi$ satisfies $v^\phi_\alpha(x)\le f(x)$ for every $x$.
--
--   This comparison principle bounds the cost of a stationary policy by any nonnegative supersolution of its evaluation equation.
-- source:
--   Standard (Bertsekas–Shreve 1978, Prop. 9.10); used for Feinberg–Liang 2022, §4 (Feinberg–Liang 2022, On the optimality equation for average cost MDPs and its validity for inventory control, Ann. Oper. Res. 317, https://arxiv.org/abs/1609.08252)

import Mathlib
import Definitions.hex_19.hex_c7.Def_FeinbergLiang_ACOE_MDP
import Definitions.hex_4c.hex_59.Def_FeinbergLiang_ACOE_Inventory
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace FeinbergLiang.ACOE

theorem vDisc_stationary_le_of_super {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (M : MDP X A) (hc : Measurable (Function.uncurry M.cost)) (φ : X → A) (hφ : Measurable φ)
    (α : ℝ) (hα : 0 ≤ α) (f : X → ℝ≥0∞) (hf : Measurable f)
    (hsup : ∀ x, M.cost x (φ x) + ENNReal.ofReal α * ∫⁻ y, f y ∂(M.q (x, φ x)) ≤ f x) (x : X) :
    vDisc M (Policy.ofStationary φ hφ) α x ≤ f x := by sorry

end FeinbergLiang.ACOE
