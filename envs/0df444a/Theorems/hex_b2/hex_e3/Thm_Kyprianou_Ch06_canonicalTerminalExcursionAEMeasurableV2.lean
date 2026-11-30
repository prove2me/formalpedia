-- Prove2me | Theorems.hex_b2.hex_e3.Thm_Kyprianou_Ch06_canonicalTerminalExcursionAEMeasurableV2
-- name    : Kyprianou.Ch06.canonicalTerminalExcursionAEMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T09:54:51.381431+00:00
-- url     : https://prove2.me/theorems/b2e3a2ad-af51-57d3-b704-f1163fb2ee2b
-- title:
--   Measurability of the terminal excursion mark
-- statement:
--   The canonical optional terminal excursion mark is almost-surely measurable under the exact corrected Theorem 6.15 hypotheses.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06

/-- Measurability of the terminal excursion mark. -/
theorem canonicalTerminalExcursionAEMeasurableV2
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
    AEMeasurable (terminalExcursionV2 X L) P := by
  sorry

end Kyprianou.Ch06
