-- Prove2me | Theorems.hex_d2.hex_47.Thm_Kyprianou_Ch05_positive_drift_killed_creeping_continuity_laplace
-- name    : Kyprianou.Ch05.positive_drift_killed_creeping_continuity_laplace
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:13:44.134992+00:00
-- url     : https://prove2.me/theorems/d2473bc7-822c-5ea3-983b-d33a9dd3c96a
-- title:
--   Continuity and exact transform of killed positive-drift creeping
-- statement:
--   The creeping probability of a killed positive-drift subordinator is continuous at strictly positive levels and tends to one as the level decreases to zero. Its Laplace transform at positive frequency β is d/K(β), where d is the drift and K includes the killing rate. No infinite jump activity assumption is needed.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_46.hex_de.Thm_Kyprianou_Ch05_canonicalKilledPotentialFamilyV1
import Theorems.hex_ca.hex_ee.Thm_Kyprianou_Ch05_creepingDensityBoundaryPositiveDriftV1
import Theorems.hex_50.hex_89.Thm_Kyprianou_Ch05_killedSubordinatorStrictMonoPositiveDriftV1
import Theorems.hex_6b.hex_2b.Thm_Kyprianou_Ch05_killedPotentialRestrictedPositiveOfStrictMonoV1
import Theorems.hex_33.hex_1b.Thm_Kyprianou_Ch05_creepingProbabilityWeightedLaplacePositiveDriftV1
import Theorems.hex_7e.hex_17.Thm_Kyprianou_Ch05_killedPotential_laplaceTransform

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch05
open scoped NNReal ENNReal

/-- Positive drift in the killed ladder model gives all interior creeping
observations and their exact Laplace transform, without any jump-activity
or sign condition on the original process's mean. -/

theorem Kyprianou.Ch05.positive_drift_killed_creeping_continuity_laplace {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y Yleft : ℝ≥0 → Ω → ℝ) (E : Ω → WithTop ℝ≥0)
    (η d : ℝ) (Pi : Measure ℝ) (K : ℝ → ℝ)
    (hY : IsKilledSubordinator P Y E η)
    (hK : IsKilledLaplaceTriplet η d Pi K)
    (hLap : ∀ (t : ℝ≥0) (β : ℝ), 0 ≤ β →
      (∫ w, Real.exp (-β * Y t w) ∂P) = Real.exp (-(t : ℝ) * (K β - η)))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hd : 0 < d) :
    let p := creepingProbability P Y E
    ContinuousOn p (Ioi 0) ∧
    Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
    ∀ β : ℝ, 0 < β →
      IntegrableOn (fun a => Real.exp (-β * a) * p a) (Ioi 0) ∧
      (∫ a in Ioi (0 : ℝ), Real.exp (-β * a) * p a ∂volume) = d / K β := by sorry
