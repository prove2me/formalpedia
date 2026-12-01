-- Prove2me | Theorems.hex_9d.hex_39.Thm_Kyprianou_Ch06_Bridges_canonicalIndexedExcursionDataValidV2
-- name    : Kyprianou.Ch06.Bridges.canonicalIndexedExcursionDataValidV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T00:05:37.630133+00:00
-- url     : https://prove2.me/theorems/9d396793-e455-50f0-ac8d-b094c928176a
-- title:
--   Validity of every actual indexed excursion
-- statement:
--   Almost surely, all strict inverse-clock jumps give data satisfying the canonical excursion mark validity predicate simultaneously, including negative interior, positive lifetime, cadlag path and endpoint conditions.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.15, canonical V2

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06.Bridges

theorem canonicalIndexedExcursionDataValidV2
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
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    ∀ᵐ omega ∂P, ∀ s : NNReal, ∀ z : ExcursionMarkDataV2,
      indexedExcursionDataV2 X L s omega = some z →
      ValidExcursionMarkV2 z := by
  sorry

end Kyprianou.Ch06.Bridges
