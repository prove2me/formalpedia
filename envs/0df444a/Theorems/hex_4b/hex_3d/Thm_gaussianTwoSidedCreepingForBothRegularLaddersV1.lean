-- Prove2me | Theorems.hex_4b.hex_3d.Thm_gaussianTwoSidedCreepingForBothRegularLaddersV1
-- name    : gaussianTwoSidedCreepingForBothRegularLaddersV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T18:32:57.320552+00:00
-- url     : https://prove2.me/theorems/4b3db561-423e-5678-9c10-1b2cf81044ae
-- title:
--   Gaussian coefficient characterizes two-sided creeping with regular ladder clocks
-- statement:
--   On a complete probability space, if a non-compound-Poisson Lévy process and its reflection both have regular ascending ladder clocks, positive creeping in both directions is equivalent to a strictly positive Gaussian coefficient.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.6(i).

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic
import Theorems.hex_26.hex_a7.Thm_Kyprianou_Ch06_closedRightHalfPlaneIdentity
import Theorems.hex_3e.hex_34.Thm_Kyprianou_Ch02_subordinatorExponentComplexLaplaceAnalyticV1
import Theorems.hex_00.hex_a4.Thm_complexExponentialSemigroupParameterUniqueV1
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Theorems.hex_bd.hex_73.Thm_canonicalRegularInverseLadderBivariateExponentV1
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_d8.hex_70.Thm_actualLadderHeightHasGenuineKilledStoppedModelV1
import Theorems.hex_cc.hex_af.Thm_killedHeightLaplaceRateTransfersThroughStoppedPathLawV1
import Theorems.hex_a8.hex_6a.Thm_Kyprianou_Ch06_actualKilledHeightComplexLawRealRay
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_17.hex_06.Thm_killedLadderFourierJumpRateIsSublinearV1
import Theorems.hex_0a.hex_4e.Thm_actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1
import Theorems.hex_8e.hex_b1.Thm_noncompoundExponentialClockExtensionPreservesLevyAndLocalTimesV1
import Theorems.hex_93.hex_c1.Thm_Kyprianou_Ch06_wienerHopfFactorisationAllFourPartsV2
import Theorems.hex_46.hex_62.Thm_Kyprianou_Ch07_creepingImpliesPositiveAscendingDrift
import Theorems.hex_4f.hex_87.Thm_Kyprianou_Ch07_positiveAscendingDriftImpliesCreeping
import Theorems.hex_91.hex_1d.Thm_Kyprianou_Ch05_killedLaplaceExponentSlopeLimitV1
import Theorems.hex_bb.hex_78.Thm_completedNaturalFiltrationFutureRectanglesV1
import Theorems.hex_31.hex_9c.Thm_Kyprianou_Ch03_completedNaturalCoordinateAdaptedV1
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem gaussianTwoSidedCreepingForBothRegularLaddersV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (ψ : ℝ → ℂ) (σ : NNReal)
    (hX : IsRealLevyProcess P X) (hNC : ¬ IsCompoundPoissonProcess P X)
    (hNd : ¬ IsCompoundPoissonProcess P (fun t w => -X t w))
    (hU : IsRegularFor P X 0 (Ici 0))
    (hD : IsRegularFor P (fun t w => -X t w) 0 (Ici 0))
    (hψ : ∀ (t : NNReal) (θ : ℝ),
      (∫ w, Complex.exp (Complex.I * ((θ*X t w : ℝ) : ℂ)) ∂P) =
        Complex.exp (-((t:ℝ):ℂ)*ψ θ))
    (hLim : Tendsto (fun θ : ℝ => ψ θ / ((θ^2:ℝ):ℂ)) atTop (𝓝 (((σ:ℝ)/2:ℝ):ℂ))) :
    ((0 < creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1 ∧
      0 < creepingProbability P (fun t w => -X t w) (fun _ => (⊤ : WithTop NNReal)) 1) ↔
      0 < σ) := by sorry
