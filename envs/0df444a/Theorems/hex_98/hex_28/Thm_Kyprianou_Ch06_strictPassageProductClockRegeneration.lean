-- Prove2me | Theorems.hex_98.hex_28.Thm_Kyprianou_Ch06_strictPassageProductClockRegeneration
-- name    : Kyprianou.Ch06.strictPassageProductClockRegeneration
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:48:33.508135+00:00
-- url     : https://prove2.me/theorems/9828fa13-8d5c-5a0f-b89b-caf885d25d2c
-- title:
--   Strict-passage supremum reward regeneration under a product clock
-- statement:
--   Given the stopped-time and value product law with the fresh increment path, strict passage decomposition, a measurable canonical supremum, and independent exponential memorylessness yield the weighted supremum regeneration identity.
-- source:
--   Kyprianou (2006), Exercise 6.7; strict passage, strong Markov and exponential memorylessness.

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Tactic.Ring
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem strictPassageProductClockRegeneration {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : ∀ t, Measurable (X t))
    (hpath : ∀ᵐ w ∂P, X 0 w = 0 ∧
      (∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) ∧
      (∀ t, BddAbove ((fun s => X s w) '' Icc 0 t)))
    (p beta x : ℝ) (hp : 0 < p)
    (tau : Omega → WithTop NNReal)
    (htau : Measurable tau)
    (hpass : ∀ w, tau w = sInf ((fun u : NNReal => (u : WithTop NNReal)) ''
      {u | 0 < u ∧ x < X u w}))
    (U : Omega → NNReal × ℝ) (hU : Measurable U)
    (hUeq : ∀ w, tau w ≠ ⊤ →
      U w = ((tau w).untopD 0,X ((tau w).untopD 0) w))
    (V : Omega → NNReal → ℝ) (hV : Measurable V)
    (hVeq : ∀ᵐ w ∂P, ∀ u, V w u =
      X ((tau w).untopD 0 + u) w - X ((tau w).untopD 0) w)
    (hJoint : let m := P.restrict {w | tau w ≠ ⊤}
      Measure.map (fun w => (U w,V w)) m =
        (Measure.map U m).prod (Measure.map (fun w t => X t w) P)) :
    (∫⁻ z : Omega × ℝ,
      if x < sSup ((fun s => X s z.1) '' Icc 0 z.2.toNNReal)
      then ENNReal.ofReal (Real.exp (-beta * sSup ((fun s => X s z.1) '' Icc 0 z.2.toNNReal)))
      else 0 ∂P.prod (expMeasure p)) =
      (∫⁻ w, if tau w = ⊤ then 0 else
        ENNReal.ofReal (Real.exp (-p * (((tau w).untopD (0:NNReal) : NNReal) : ℝ) -
          beta * X ((tau w).untopD 0) w)) ∂P) *
      (∫⁻ z : Omega × ℝ, ENNReal.ofReal (Real.exp
        (-beta * sSup ((fun s => X s z.1) '' Icc 0 z.2.toNNReal)))
        ∂P.prod (expMeasure p)) := by
  sorry
end Kyprianou.Ch06
