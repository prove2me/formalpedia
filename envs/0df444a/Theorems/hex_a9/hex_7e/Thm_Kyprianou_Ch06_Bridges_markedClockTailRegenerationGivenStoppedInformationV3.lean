-- Prove2me | Theorems.hex_a9.hex_7e.Thm_Kyprianou_Ch06_Bridges_markedClockTailRegenerationGivenStoppedInformationV3
-- name    : Kyprianou.Ch06.Bridges.markedClockTailRegenerationGivenStoppedInformationV3
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T15:59:53.763598+00:00
-- url     : https://prove2.me/theorems/a97e31c1-ebf5-5916-b2f4-29825145059c
-- title:
--   Kyprianou.Ch06.Bridges.markedClockTailRegenerationGivenStoppedInformationV3
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch06.Bridges.markedClockTailRegenerationGivenStoppedInformationV3 from oversized parent candidate 65bd6347055df5efe44f616f3a1439ed3bb257c441a5cf76283ec67babe79328.
-- source:
--   candidate-decomposition:1c03ca49-7e8d-54a1-be10-0c14ef98c192:65bd6347055df5efe44f616f3a1439ed3bb257c441a5cf76283ec67babe79328

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.markedClockTailRegenerationGivenStoppedInformationV3
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal -> Omega -> Real)
    (F : NNReal -> MeasurableSpace Omega)
    (L : NNReal -> Omega -> NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : forall (t : NNReal) (A : Set Omega), P A = 0 -> @MeasurableSet Omega (F t) A)
    (hAdapted : forall t : NNReal, @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : forall (s : NNReal) (k : Nat) (times : Fin k -> NNReal) (A : Fin k -> Set Real) (B : Set Omega), (forall i, MeasurableSet (A i)) -> @MeasurableSet Omega (F s) B -> P {omega | omega ∈ B /\ (forall i : Fin k, X (s + times i) omega - X s omega ∈ A i)} = P B * P {omega | forall i : Fin k, X (times i) omega ∈ A i})
    (hMarked : IsIndependentlyMarkedMaximumClock P X L)
    (s : NNReal)
    (H : Set Omega)
    (hH : MeasurableSet[InformationAtStop F (fun w => excursionInverseClockV2 L s w)] H)
    (B : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2)))
    (hB : MeasurableSet B) :
    P {w | (s : WithTop NNReal) < totalLocalTimeV2 L w ∧ w ∈ H ∧
      (if totalLocalTimeV2 L w = ⊤ then ⊤ else
        (((totalLocalTimeV2 L w).untopD 0 - s : NNReal) : WithTop NNReal),
        terminalExcursionV2 X L w,
        ((preterminalExcursionConfigurationV2 X L w).restrict
          {a : NNReal × ExcursionMarkV2 | s < a.1}).map
          (fun a => (a.1 - s, a.2))) ∈ B} =
      P {w | (s : WithTop NNReal) < totalLocalTimeV2 L w ∧ w ∈ H} *
        P {w | (totalLocalTimeV2 L w, terminalExcursionV2 X L w,
          preterminalExcursionConfigurationV2 X L w) ∈ B} := by sorry
