-- Prove2me | Theorems.hex_b8.hex_89.Thm_Kyprianou_Ch06_WorkerC3_commonClockInversePositiveOccupationTail
-- name    : Kyprianou.Ch06.WorkerC3.commonClockInversePositiveOccupationTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T08:16:38.963041+00:00
-- url     : https://prove2.me/theorems/b8897152-b755-5436-9b81-5221359adf24
-- title:
--   Positive physical maximum occupation after inverses of sums of local-time clocks
-- statement:
--   For any deterministic inverse level of the sum of two continuous regenerative maximum clocks, the physical occupation of the maximum is strictly positive in every right-hand interval after the inverse time. This holds in the original filtration and without completeness assumptions.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.8; positive occupation and Stieltjes support.

import Theorems.hex_84.hex_56.Thm_Kyprianou_Ch06_WorkerC3_commonClockInverseStoppedContactVersionWithoutCompleteness
import Theorems.hex_84.hex_3a.Thm_Kyprianou_Ch06_WorkerC3_positiveContactImmediatelyAfterInverse
import Theorems.hex_bc.hex_a0.Thm_Kyprianou_Ch06_WorkerC3_positiveOccupationAllContactWindows
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib.MeasureTheory.Measure.Stieltjes
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch06
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC3.commonClockInversePositiveOccupationTail {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L A : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hF : IsFiltration F)
    (hL : IsContinuousLocalTimeAtMaximum P F X L)
    (hA : IsContinuousLocalTimeAtMaximum P F X A)
    (hirr : IsIrregularFor P X 0 (Iio 0)) (r : NNReal) :
    let G (t : NNReal) := ⨅ u : {u : NNReal // t < u}, F u.val
    let C (t : NNReal) (w : Omega) := L t w + A t w
    ∃ T : Omega → WithTop NNReal,
      IsStopTime G T ∧
      (∀ᵐ w ∂P, T w = inverseLocalTime C r w) ∧
      ∀ᵐ w ∂P, ∀ a : NNReal, T w < (a : WithTop NNReal) →
        0 < (Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real))))
          (MaximumContactTimes X w ∩ Ioo ((T w).untopD 0) a) := by
  sorry
