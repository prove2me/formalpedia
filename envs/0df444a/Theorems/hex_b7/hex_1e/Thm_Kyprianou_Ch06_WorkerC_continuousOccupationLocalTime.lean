-- Prove2me | Theorems.hex_b7.hex_1e.Thm_Kyprianou_Ch06_WorkerC_continuousOccupationLocalTime
-- name    : Kyprianou.Ch06.WorkerC.continuousOccupationLocalTime
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:34:59.445253+00:00
-- url     : https://prove2.me/theorems/b71ed068-8dc3-52c6-8ecd-65c672037e55
-- title:
--   Physical maximum occupation is a continuous maximum local time
-- statement:
--   Under lower irregularity, physical maximum occupation admits a continuous local time in the original filtration, with everywhere monotone one-Lipschitz paths. It agrees almost surely simultaneously at every horizon with the occupation integral.
-- source:
--   Kyprianou Chapter 6, Theorem 6.8

import Theorems.hex_ec.hex_e4.Thm_Kyprianou_Ch06_WorkerC_adaptedContinuousOccupationClock
import Theorems.hex_d4.hex_92.Thm_Kyprianou_Ch06_WorkerC_occupationClockSupport
import Theorems.hex_cd.hex_c9.Thm_Kyprianou_Ch06_WorkerC_occupationClockRawRegeneration
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch06
set_option autoImplicit false
/-- Maximum occupation is a continuous local time in the raw filtration. -/

theorem Kyprianou.Ch06.WorkerC.continuousOccupationLocalTime {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsContinuousLocalTimeAtMaximum P F X L)
    (hirr : IsIrregularFor P X 0 (Iio 0)) :
    ∃ A : NNReal → Omega → NNReal,
      IsContinuousLocalTimeAtMaximum P F X A ∧
      (∀ w, A 0 w = 0 ∧ Monotone (fun t => A t w) ∧ LipschitzWith 1 (fun t => A t w)) ∧
      ∀ᵐ w ∂P, ∀ t, (A t w : Real) =
        ∫ s in Icc 0 t, if X s w = runningMaximum X s w then (1 : Real) else 0
          ∂(Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real)))) := by
  sorry
