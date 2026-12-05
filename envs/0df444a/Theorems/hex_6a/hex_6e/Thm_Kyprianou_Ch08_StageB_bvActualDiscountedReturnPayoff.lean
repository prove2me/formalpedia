-- Prove2me | Theorems.hex_6a.hex_6e.Thm_Kyprianou_Ch08_StageB_bvActualDiscountedReturnPayoff
-- name    : Kyprianou.Ch08.StageB.bvActualDiscountedReturnPayoff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:34:23.311367+00:00
-- url     : https://prove2.me/theorems/6a6e369a-2bf5-5428-a758-04bd4cde6c7c
-- title:
--   Actual discounted BV point-return equals the weighted strict ruin payoff
-- statement:
--   For the actual BV positive-drift Chapter 8 source, the discounted point-return transform equals its exponential overshoot reward at the first strict ruin, using the actual stopped time/deficit product and fixed-root upper transform.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_3b.hex_0a.Thm_Kyprianou_Ch08_StageB_bvActualZeroReturnAfterRuinGeometry
import Theorems.hex_00.hex_45.Thm_Kyprianou_Ch08_StageB_bvActualNoEarlierOriginContact
import Theorems.hex_74.hex_20.Thm_Kyprianou_Ch08_StageB_firstZeroReturnClockAsRuinPlusFreshUpcrossing
import Theorems.hex_91.hex_53.Thm_Kyprianou_Ch08_StageB_discountedReturnFromStoppedClock
import Theorems.hex_c8.hex_d5.Thm_Kyprianou_Ch04_exercise41PositiveDepartureV7

open Filter MeasureTheory ProbabilityTheory Set AvramDividend.Classical
  Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

/-- For the actual origin return of a positive-drift BV Chapter 8 source,
    its discounted payoff equals the Esscher-weighted actual ruin payoff
    on the finite strict ruin event. -/

theorem Kyprianou.Ch08.StageB.bvActualDiscountedReturnPayoff {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    (A : SpectrallyNegativeLevy P F)
    (hBV : A.BoundedVariation) (hd : 0 < A.drift)
    (D : SpectrallyNegativeModel Ω P) (hA : ∀ᵐ w ∂P, ∀ t, A.X t w = D.X t w)
    (hJ : Measurable (fun p : ℝ≥0 × Ω => A.X p.1 p.2))
    (hL : Measurable (fun p : ℝ≥0 × Ω => Function.leftLim (fun u => A.X u p.2) p.1))
    (p c : ℝ) :
    let τ := tauMinus A.X 0
    let E : Set Ω := {w | τ w ≠ ⊤}
    let r : Ω → ℝ≥0 := fun w => (τ w).untopD 0
    let Z : Ω → ℝ := fun w => -A.X (r w) w
    let Y : Ω → (ℝ≥0 → ℝ) := fun w t => A.X (r w+t) w - A.X (r w) w
    Measurable τ →
    (Measure.map (fun w => ((r w,Z w),Y w)) (P.restrict E) =
      ((P.restrict E).map (fun w => (r w,Z w))).prod (P.map (fun w t => A.X t w))) →
    (∀ z : ℝ, 0 ≤ z →
      (∫⁻ w, ENNReal.ofReal (discountedAt p (tauPlus A.X z w)) ∂P) =
        ENNReal.ofReal (Real.exp (-c*z))) →
    (∫⁻ w, ENNReal.ofReal (discountedAt p (hitNegative D.X 0 w)) ∂P) =
      ∫⁻ w in E, ENNReal.ofReal (Real.exp (-p * (r w : ℝ) + c * A.X (r w) w)) ∂P := by sorry
