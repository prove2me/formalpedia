-- Prove2me | Theorems.hex_97.hex_9c.Thm_Kyprianou_Ch06_Bridges_regularClockPriorAtInverseInformationV3
-- name    : Kyprianou.Ch06.Bridges.regularClockPriorAtInverseInformationV3
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T15:40:36.079463+00:00
-- url     : https://prove2.me/theorems/979c1c5f-e80d-5840-ac13-f74723a079be
-- title:
--   Kyprianou.Ch06.Bridges.regularClockPriorAtInverseInformationV3
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch06.Bridges.regularClockPriorAtInverseInformationV3 from oversized parent candidate c7087698bf39055712cf1bbd02831447444bd8398e64c0096ee0a5da431b2840.
-- source:
--   candidate-decomposition:abce673b-ba07-5911-bee7-df8223a72d3c:c7087698bf39055712cf1bbd02831447444bd8398e64c0096ee0a5da431b2840

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.regularClockPriorAtInverseInformationV3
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
    (hRegular : ∀ᵐ w ∂P, Continuous (fun t : NNReal => L t w) ∧ L 0 w = 0)
    (s : NNReal)
    (A : Set (Measure (NNReal × ExcursionMarkV2)))
    (hA : MeasurableSet A) :
    MeasurableSet[InformationAtStop F (fun w => excursionInverseClockV2 L s w)]
      {w | (preterminalExcursionConfigurationV2 X L w).restrict
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} := by sorry
