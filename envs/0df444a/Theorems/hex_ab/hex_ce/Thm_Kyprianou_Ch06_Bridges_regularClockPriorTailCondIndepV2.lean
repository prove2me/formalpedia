-- Prove2me | Theorems.hex_ab.hex_ce.Thm_Kyprianou_Ch06_Bridges_regularClockPriorTailCondIndepV2
-- name    : Kyprianou.Ch06.Bridges.regularClockPriorTailCondIndepV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T14:18:31.737676+00:00
-- url     : https://prove2.me/theorems/abce673b-ba07-5911-bee7-df8223a72d3c
-- title:
--   Kyprianou.Ch06.Bridges.regularClockPriorTailCondIndepV2
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch06.Bridges.regularClockPriorTailCondIndepV2 from oversized parent candidate c93b1f3d1b472a62a0434c618e5e95ddbe0555a444b499b879f77044ffeb428c.
-- source:
--   candidate-decomposition:9538bc0e-9f34-5d71-8110-c802901959af:c93b1f3d1b472a62a0434c618e5e95ddbe0555a444b499b879f77044ffeb428c

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.regularClockPriorTailCondIndepV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal -> Omega -> Real)
    (F : NNReal -> MeasurableSpace Omega)
    (L : NNReal -> Omega -> NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : forall (t : NNReal) (A : Set Omega), P A = 0 -> @MeasurableSet Omega (F t) A)
    (hAdapted : forall t : NNReal, @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : forall (s : NNReal) (k : Nat) (times : Fin k -> NNReal) (A : Fin k -> Set Real) (B : Set Omega), (forall i, MeasurableSet (A i)) -> @MeasurableSet Omega (F s) B -> P {omega | omega ∈ B /\ (forall i : Fin k, X (s + times i) omega - X s omega ∈ A i)} = P B * P {omega | forall i : Fin k, X (times i) omega ∈ A i}) (hRegular : ∀ᵐ w ∂P, Continuous (fun t : NNReal => L t w) ∧ L 0 w = 0) :
    let life := totalLocalTimeV2 L
    let term := terminalExcursionV2 X L
    let config := preterminalExcursionConfigurationV2 X L
    let prior (s : NNReal) (w : Omega) := (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}
    let tail (s : NNReal) (w : Omega) : WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) := (if life w = ⊤ then ⊤ else (((life w).untopD 0 - s : NNReal) : WithTop NNReal), term w, ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a => (a.1 - s, a.2)))
    forall (s : NNReal) (A : Set (Measure (NNReal × ExcursionMarkV2))) (B : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2))), MeasurableSet A -> MeasurableSet B -> (MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∧ MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} ∧ Disjoint {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} {a : NNReal × ExcursionMarkV2 | s < a.1} ∧ ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪ {a : NNReal × ExcursionMarkV2 | s < a.1} = Set.univ)) -> P {w | (s : WithTop NNReal) < life w /\ prior s w ∈ A /\ tail s w ∈ B} * P {w | (s : WithTop NNReal) < life w} = P {w | (s : WithTop NNReal) < life w /\ prior s w ∈ A} * P {w | (s : WithTop NNReal) < life w /\ tail s w ∈ B} := by sorry
