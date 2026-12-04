-- Prove2me | Theorems.hex_73.hex_5d.Thm_boundedVariationCreepingFromActualClockSlopeV1
-- name    : boundedVariationCreepingFromActualClockSlopeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:16:10.594877+00:00
-- url     : https://prove2.me/theorems/735d2e62-7573-5ba5-984f-8f69d1da565a
-- title:
--   The actual ascending ladder-height drift from an initial bounded-variation slope
-- statement:
--   For an actual admissible ascending ladder clock with the correct occupation identity and bivariate exponent, an initial path slope delta gives the ladder-height drift a times max(delta,0), where a is the time spent at the maximum per unit of local time. Thus positive creeping is equivalent to positivity of this product.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.6(ii), using the ladder-time slope from Corollary 6.11.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_91.hex_1d.Thm_Kyprianou_Ch05_killedLaplaceExponentSlopeLimitV1
import Theorems.hex_a8.hex_6a.Thm_Kyprianou_Ch06_actualKilledHeightComplexLawRealRay
import Theorems.hex_48.hex_6c.Thm_Kyprianou_Ch06_ascendingLadderTimeDriftV2
import Theorems.hex_46.hex_62.Thm_Kyprianou_Ch07_creepingImpliesPositiveAscendingDrift
import Theorems.hex_4f.hex_87.Thm_Kyprianou_Ch07_positiveAscendingDriftImpliesCreeping
import Theorems.hex_a9.hex_0f.Thm_realRayLadderBernsteinTripletExistsForCompatibleClockV1
import Theorems.hex_a9.hex_9d.Thm_runningMaximumInheritsPositivePartOfInitialSlopeV1
open MeasureTheory Filter Set ProbabilityTheory Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 750000

theorem boundedVariationCreepingFromActualClockSlopeV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω)
    (L : NNReal → Ω → NNReal) (κ : ℂ → ℂ → ℂ)
    (δ : ℝ) (a : NNReal)
    (hX : IsRealLevyProcess P X) (hNC : ¬ IsCompoundPoissonProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Ω), P A = 0 → MeasurableSet[F t] A)
    (hAdapted : ∀ t, Measurable[F t] (X t))
    (hIndependent : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal)
      (A : Fin k → Set ℝ) (B : Set Ω),
      (∀ i, MeasurableSet (A i)) → MeasurableSet[F s] B →
      P {w | w ∈ B ∧ ∀ i, X (s+times i) w - X s w ∈ A i} =
        P B * P {w | ∀ i, X (times i) w ∈ A i})
    (hκ : ∀ a b : ℂ, 0 ≤ a.re → 0 ≤ b.re → ∀ t : NNReal,
      (∫ w, let tau := inverseLocalTime L t w
        if tau = ⊤ then (0:ℂ) else Complex.exp
          (-a * (↑((tau.untopD 0 : NNReal) : ℝ) : ℂ) -
            b * (↑(runningMaximum X (tau.untopD 0) w) : ℂ)) ∂P) =
      Complex.exp (-((t : ℝ) : ℂ) * κ a b))
    (hSlope : ∀ᵐ w ∂P, Tendsto (fun t : NNReal => X t w/(t:ℝ)) (𝓝[Ioi 0] 0) (𝓝 δ))
    (hOcc : ∀ᵐ w ∂P, ∀ t : NNReal,
      (∫ s in Icc (0:NNReal) t, if X s w = runningMaximum X s w then (1:ℝ) else 0
        ∂(Measure.map Real.toNNReal (volume.restrict (Ici (0:ℝ))))) = (a:ℝ)*(L t w:ℝ)) :
    (0 < creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1 ↔
      0 < max δ 0 * (a:ℝ)) := by sorry
