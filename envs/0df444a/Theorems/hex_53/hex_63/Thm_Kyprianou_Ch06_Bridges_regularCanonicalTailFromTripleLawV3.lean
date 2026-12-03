-- Prove2me | Theorems.hex_53.hex_63.Thm_Kyprianou_Ch06_Bridges_regularCanonicalTailFromTripleLawV3
-- name    : Kyprianou.Ch06.Bridges.regularCanonicalTailFromTripleLawV3
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T17:19:34.508786+00:00
-- url     : https://prove2.me/theorems/53637ae3-33ea-5f68-b245-d4e17f9b8749
-- title:
--   Kyprianou.Ch06.Bridges.regularCanonicalTailFromTripleLawV3
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch06.Bridges.regularCanonicalTailFromTripleLawV3 from oversized parent candidate cf23df5b7406e06823594688ed9128c5644adbada1ebe6c9f2192ded4236dce6.
-- source:
--   candidate-decomposition:325e08b7-d4a6-5900-b5d3-c7a24114cee5:cf23df5b7406e06823594688ed9128c5644adbada1ebe6c9f2192ded4236dce6

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

namespace Kyprianou.Ch06.Bridges
theorem regularCanonicalTailFromTripleLawV3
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
    (hMesh : ∀ s : NNReal, ∀ᵐ w ∂P, Tendsto (fun n : Nat => excursionInverseClockV2 L (s + 1 / ((n : NNReal) + 1)) w) atTop (nhds (excursionInverseClockV2 L s w)))
    (s : NNReal) (H : Set Omega)
    (hH : MeasurableSet[InformationAtStop F (fun w => excursionInverseClockV2 L s w)] H)
    (B : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2)))
    (hB : MeasurableSet B)
    (hPathLaw : ∀ C : Set (NNReal -> Real × Real × NNReal), MeasurableSet C ->
      P {w | w ∈ H ∧ excursionInverseClockV2 L s w ≠ ⊤ ∧
        ShiftedLocalTimeTriple X L (excursionInverseClockV2 L s) w ∈ C} =
      P {w | w ∈ H ∧ excursionInverseClockV2 L s w ≠ ⊤} *
        P {w | OriginalLocalTimeTriple X L w ∈ C}) :
    let life := totalLocalTimeV2 L
    let term := terminalExcursionV2 X L
    let config := preterminalExcursionConfigurationV2 X L
    let actual (w : Omega) := (life w, term w, config w)
    let tail (w : Omega) : WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) :=
      (if life w = ⊤ then ⊤ else (((life w).untopD 0 - s : NNReal) : WithTop NNReal), term w,
        ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a => (a.1 - s, a.2)) )
    P {w | (s : WithTop NNReal) < life w ∧ w ∈ H ∧ tail w ∈ B} =
      P {w | (s : WithTop NNReal) < life w ∧ w ∈ H} * P {w | actual w ∈ B} := by sorry
end Kyprianou.Ch06.Bridges
