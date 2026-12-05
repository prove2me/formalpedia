-- Prove2me | Theorems.hex_54.hex_c9.Thm_Kyprianou_Ch08_StageB_negative_point_two_discount_restart_product
-- name    : Kyprianou.Ch08.StageB.negative_point_two_discount_restart_product
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:29:37.841483+00:00
-- url     : https://prove2.me/theorems/54c9b169-1cfc-5ac2-a295-a0e08164f025
-- title:
--   Two-discount product evaluation after first negative crossing
-- statement:
--   Given the actual finite stopped-time, deficit and fresh-path product law, and the post-ruin strict upward clock description of a negative point visit, the two-discount hitting payoff is the stopped exponential deficit payoff, with fresh-path discount equal to the sum of both discounts.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_46.hex_86.Thm_Kyprianou_Ch08_StageB_rawStrictUpcrossingClock
import Theorems.hex_1a.hex_16.Thm_Kyprianou_Ch08_StageB_discountedRestartProductReward
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.negative_point_two_discount_restart_product {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hJoint : Measurable (fun a : ℝ≥0 × Ω => X a.1 a.2))
    (hRight : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (p u x c : ℝ) :
    let τ := tauMinus X (-x)
    let T := hitNegative X x
    let E : Set Ω := {w | τ w ≠ ⊤}
    let r : Ω → ℝ≥0 := fun w => (τ w).untopD 0
    let Z : Ω → ℝ := fun w => -x-X (r w) w
    let Y : Ω → (ℝ≥0 → ℝ) := fun w t => X (r w+t) w - X (r w) w
    Measurable τ →
    (∀ᵐ w ∂(P.restrict E), 0 ≤ Z w) →
    (Measure.map (fun w => ((r w,Z w),Y w)) (P.restrict E) =
      ((P.restrict E).map (fun w => (r w,Z w))).prod (P.map (fun w t => X t w))) →
    (∀ᵐ w ∂P, τ w ≠ ⊤ →
      T w = (r w : WithTop ℝ≥0) + tauPlus (fun t (_ : Unit) => Y w t) (Z w) ()) →
    (∀ z : ℝ, 0 ≤ z →
      (∫⁻ w, ENNReal.ofReal (discountedAt (p+u) (tauPlus X z w)) ∂P) =
        ENNReal.ofReal (Real.exp (-c*z))) →
    (∫⁻ w, ENNReal.ofReal (hitTwoTimePayoff X p u x w) ∂P) =
      ∫⁻ w in E, ENNReal.ofReal (Real.exp (-p * (r w : ℝ) + c * (X (r w) w + x))) ∂P := by sorry
