-- Prove2me | Theorems.hex_78.hex_15.Thm_FeinbergLiang_ACOE_vDisc_stationary_eq
-- name    : FeinbergLiang.ACOE.vDisc_stationary_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:16:52.784052+00:00
-- url     : https://prove2.me/theorems/78153ab9-607e-57a0-a4c2-6362e3fc8563
-- title:
--   Evaluation equation for the discounted cost of a stationary policy
-- statement:
--   Let $M$ be an MDP with nonnegative measurable cost $c$ and kernel $q$, $\phi$ a measurable stationary policy and $\alpha\ge0$. Then $x\mapsto v^\phi_\alpha(x)$ is measurable and
--
--   $$v^\phi_\alpha(x)=c(x,\phi(x))+\alpha\int_X v^\phi_\alpha(y)\,q(dy\mid x,\phi(x))\quad\text{for all }x,$$
--
--   with values in $[0,\infty]$.
--
--   In particular, if $\phi$ is optimal for the discount factor $\alpha$, the optimal value function satisfies the evaluation equation of $\phi$.
-- source:
--   Standard (Bertsekas–Shreve 1978, Prop. 9.8); used for Feinberg–Liang 2022, (4.18) (Feinberg–Liang 2022, On the optimality equation for average cost MDPs and its validity for inventory control, Ann. Oper. Res. 317, https://arxiv.org/abs/1609.08252)

import Mathlib
import Definitions.hex_19.hex_c7.Def_FeinbergLiang_ACOE_MDP
import Definitions.hex_4c.hex_59.Def_FeinbergLiang_ACOE_Inventory
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace FeinbergLiang.ACOE

theorem vDisc_stationary_eq {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (M : MDP X A) (hc : Measurable (Function.uncurry M.cost)) (φ : X → A) (hφ : Measurable φ)
    (α : ℝ) (hα : 0 ≤ α) :
    Measurable (fun x => vDisc M (Policy.ofStationary φ hφ) α x) ∧
    ∀ x, vDisc M (Policy.ofStationary φ hφ) α x =
      M.cost x (φ x) + ENNReal.ofReal α *
        ∫⁻ y, vDisc M (Policy.ofStationary φ hφ) α y ∂(M.q (x, φ x)) := by sorry

end FeinbergLiang.ACOE
