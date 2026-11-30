-- Prove2me | Theorems.hex_b0.hex_51.Thm_Kyprianou_Ch06_Bridges_actualExcursionNoFixedLiveLabelV2
-- name    : Kyprianou.Ch06.Bridges.actualExcursionNoFixedLiveLabelV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:13:51.049235+00:00
-- url     : https://prove2.me/theorems/b051cb64-7e57-567c-b0e5-43067e99048f
-- title:
--   No excursion at a deterministic surviving positive local-time label
-- statement:
--   At any deterministic positive local-time level strictly before total local time, the left and right inverse-clock values agree almost surely, for both continuous and independently marked local time.
-- source:
--   Kyprianou (2006), Theorems 6.10 and 6.15

import Mathlib
import Theorems.hex_e1.hex_ef.Thm_Kyprianou_Ch06_ascendingLadderSubordinatorDichotomyV3
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Theorems.hex_2c.hex_76.Thm_Kyprianou_Ch06_Bridges_bivariateSubordinatorChronologicalNoFixedJumpV2
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.actualExcursionNoFixedLiveLabelV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (t : NNReal) (ht : 0 < t) :
    ∀ᵐ w ∂P, (t : WithTop NNReal) < totalLocalTimeV2 L w →
      excursionInverseClockLeftV2 L t w = excursionInverseClockV2 L t w := by
  sorry
