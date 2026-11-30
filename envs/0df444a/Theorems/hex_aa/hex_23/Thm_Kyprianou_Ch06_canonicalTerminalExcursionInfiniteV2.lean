-- Prove2me | Theorems.hex_aa.hex_23.Thm_Kyprianou_Ch06_canonicalTerminalExcursionInfiniteV2
-- name    : Kyprianou.Ch06.canonicalTerminalExcursionInfiniteV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T00:11:16.419132+00:00
-- url     : https://prove2.me/theorems/aa232b37-b196-460a-ae73-81774ef8cc5f
-- title:
--   Infinite terminal mark when local time is finite
-- statement:
--   Prove that finite total local time is attained and the terminal inverse-clock jump supplies a genuine infinite-lifetime mark.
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

/-- Infinite terminal mark when local time is finite. -/
theorem canonicalTerminalExcursionInfiniteV2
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
    ∀ᵐ omega ∂P, totalLocalTimeV2 L omega ≠ ⊤ →
      ∃ m : ExcursionMarkV2, terminalExcursionV2 X L omega = some m ∧
        excursionLifetimeV2 m = ⊤ := by
  sorry

end Kyprianou.Ch06
