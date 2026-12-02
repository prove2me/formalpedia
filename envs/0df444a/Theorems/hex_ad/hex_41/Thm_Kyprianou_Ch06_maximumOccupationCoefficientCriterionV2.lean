-- Prove2me | Theorems.hex_ad.hex_41.Thm_Kyprianou_Ch06_maximumOccupationCoefficientCriterionV2
-- name    : Kyprianou.Ch06.maximumOccupationCoefficientCriterionV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:11:22.257395+00:00
-- url     : https://prove2.me/theorems/ad4162f0-24b1-599a-8e11-661d5a78a8aa
-- title:
--   Theorem 6.8 (corrected): occupation coefficient existence and criterion
-- statement:
--   For each continuous local time at the maximum of a Levy process regular for the closed positive half-line, there exists a nonnegative occupation coefficient satisfying the pathwise occupation identity, and it is positive exactly in the bounded-variation, negative-half-line irregular case.
-- source:
--   Kyprianou (2006), Theorem 6.8 and its proof, printed p. 146.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06

/-- Theorem 6.8: ordinary time at the running supremum is a positive
multiple of local time exactly for bounded-variation Levy processes that
are irregular at zero for the open negative half-line. Bounded variation
is specified by uniform bounds for every finite sample-path partition. -/
theorem maximumOccupationCoefficientCriterionV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hClosedRegular : IsRegularFor P X 0 (Set.Ici 0))
    (hL : IsContinuousLocalTimeAtMaximum P F X L) :
    ∃ a : NNReal,
      (∀ᵐ omega ∂P, ∀ t : NNReal,
      (∫ s in Set.Icc (0 : NNReal) t,
        if X s omega = runningMaximum X s omega
        then (1 : Real) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real))))) =
          (a : Real) * (L t omega : Real)) ∧
      (0 < a ↔
      ((∀ᵐ omega ∂P, ∀ T : NNReal,
          ∃ C : Real, 0 ≤ C ∧
            ∀ (n : Nat) (times : Fin (n + 1) → NNReal),
              StrictMono times → times (Fin.last n) ≤ T →
              (∑ i : Fin n,
                |X (times i.succ) omega -
                  X (times i.castSucc) omega|) ≤ C) ∧
        IsIrregularFor P X 0 (Set.Iio 0))) := by
  sorry

end Kyprianou.Ch06
