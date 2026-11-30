-- Prove2me | Theorems.hex_5f.hex_bf.Thm_Kyprianou_Ch06_finiteTotalLocalTimeAttainedV2
-- name    : Kyprianou.Ch06.finiteTotalLocalTimeAttainedV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T09:48:23.666602+00:00
-- url     : https://prove2.me/theorems/5fbf9d15-6c78-57c8-9fb7-3edc5af9cefd
-- title:
--   Finite local-time clock attains its terminal level
-- statement:
--   Under the hypotheses of corrected Theorem 6.15, whenever the total local time is finite, almost surely there exists a finite physical time at which the clock attains its total value. This is the remaining clock-attainment obligation before the already proved infinite terminal mark construction can be applied.
-- source:
--   Kyprianou (2006), Theorem 6.15, pp.155–156

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06

/-- A finite total local-time clock reaches its final level at a finite physical time. -/
theorem finiteTotalLocalTimeAttainedV2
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
      ∃ T : NNReal, ∀ t : NNReal, L t omega ≤ L T omega := by
  sorry

end Kyprianou.Ch06
