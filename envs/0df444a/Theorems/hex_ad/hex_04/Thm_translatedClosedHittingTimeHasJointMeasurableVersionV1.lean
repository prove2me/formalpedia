-- Prove2me | Theorems.hex_ad.hex_04.Thm_translatedClosedHittingTimeHasJointMeasurableVersionV1
-- name    : translatedClosedHittingTimeHasJointMeasurableVersionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:30:13.22676+00:00
-- url     : https://prove2.me/theorems/ad04179f-d1b8-53c9-bd81-1b8de774877d
-- title:
--   Jointly measurable hitting times of translated closed Lévy targets
-- statement:
--   The positive hitting time of a translate of a fixed closed set has a version jointly measurable in the translation and the sample path on the complete sample space. Equality with the actual hitting time holds almost surely for each fixed translation.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.12: proof of the resolvent criterion.

import Mathlib
import Theorems.hex_84.hex_ef.Thm_Kyprianou_Ch03_delayedOpenHitStoppingV1
import Theorems.hex_aa.hex_5e.Thm_Kyprianou_Ch03_closedHitDelayedApproxAEEqV1
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem translatedClosedHittingTimeHasJointMeasurableVersionV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (X : NNReal → Ω → ℝ)
    (hX : IsLevyProcess X P) (hm : ∀ t, Measurable (X t))
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (hFC : F.IsRightContinuous)
    (hr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (K : Set ℝ) (hK : IsClosed K) :
    ∃ T : ℝ × Ω → WithTop NNReal, Measurable T ∧ ∀ x,
      (fun w => T (x,w)) =ᵐ[P] Kyprianou.Ch03.firstHittingTime X {y | y-x ∈ K} := by sorry
