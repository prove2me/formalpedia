-- Prove2me | Theorems.hex_a3.hex_6b.Thm_Kyprianou_Ch06_WorkerC_continuousKilledLadderStoppedInterface
-- name    : Kyprianou.Ch06.WorkerC.continuousKilledLadderStoppedInterface
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T19:24:43.282014+00:00
-- url     : https://prove2.me/theorems/a36bf675-715f-5554-8381-3ae21ec24c13
-- title:
--   Continuous killed ladder stopped filtration interface
-- statement:
--   For the continuous admissible maximum clock, the actual inverse ladder coordinates and survival event are adapted to the stopped information intersected with the ambient sigma algebra. Killed increment regeneration holds relative to this monotone filtration.
-- source:
--   Kyprianou Chapter 6 Worker C: killed ladder representation

import Theorems.hex_28.hex_c0.Thm_Kyprianou_Ch06_WorkerC_continuousKilledLadderIncrementRegeneration
import Theorems.hex_74.hex_ed.Thm_Kyprianou_Ch01_aemeasurableRightContinuousRealRandomTimeEvaluation
import Theorems.hex_f7.hex_7f.Thm_Kyprianou_Ch06_WorkerC_stoppedInformationNestedTimes
import Theorems.hex_d5.hex_67.Thm_Kyprianou_Ch06_WorkerC_stoppedRealEvaluationComplete
import Theorems.hex_b7.hex_05.Thm_Kyprianou_Ch06_WorkerC_orderedLadderIncrementProduct
import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Theorems.hex_ab.hex_f5.Thm_Kyprianou_Ch06_WorkerC_continuousInverseContact
import Theorems.hex_0b.hex_76.Thm_Kyprianou_Ch06_WorkerC_finiteLadderMeasurableMonotone
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Theorems.hex_c6.hex_81.Thm_Kyprianou_Ch06_inverseLocalTimeStoppingTimesComplete
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.continuousKilledLadderStoppedInterface
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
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
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :

    let T : NNReal → Omega → WithTop NNReal := fun r w => inverseLocalTime L r w
    let Y : NNReal → Omega → NNReal × NNReal := fun r w =>
      ((T r w).untopD 0,(runningMaximum X ((T r w).untopD 0) w).toNNReal)
    let G : NNReal → MeasurableSpace Omega := fun r => InformationAtStop F (T r) ⊓ m
    let S : NNReal → Set Omega := fun r => {w | T r w ≠ ⊤}
    (∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0) →
    Monotone G ∧ (∀ t, G t ≤ m) ∧
    (∀ t, @Measurable Omega (NNReal × NNReal) (G t) inferInstance (Y t)) ∧
    (∀ t, @MeasurableSet Omega (G t) (S t)) ∧ Antitone S ∧
    (∀ s t : NNReal, ∀ D : Set Omega, @MeasurableSet Omega (G s) D →
      ∀ B : Set (NNReal × NNReal), MeasurableSet B →
        P (D ∩ S (s+t) ∩ {w | Y (s+t) w - Y s w ∈ B}) =
          P (D ∩ S s) * P (S t ∩ Y t ⁻¹' B)) := by
  sorry
