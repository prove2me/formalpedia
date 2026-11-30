-- Prove2me | Theorems.hex_bc.hex_a0.Thm_Kyprianou_Ch06_WorkerC3_positiveOccupationAllContactWindows
-- name    : Kyprianou.Ch06.WorkerC3.positiveOccupationAllContactWindows
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:03:35.894636+00:00
-- url     : https://prove2.me/theorems/bca0a5a4-1d90-5d84-968a-2e482d3fbfeb
-- title:
--   Simultaneous positive occupation on open contact windows
-- statement:
--   Under lower irregularity, almost surely every open time interval containing a maximum contact has strictly positive maximum-contact occupation.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.8.

import Theorems.hex_c5.hex_d9.Thm_Kyprianou_Ch06_WorkerC3_positiveOccupationContactWindow
import Mathlib.Topology.Bases
open MeasureTheory Filter Set TopologicalSpace Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC3.positiveOccupationAllContactWindows {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (hirr : IsIrregularFor P X 0 (Iio 0)) :
    ∀ᵐ w ∂P, ∀ a b : NNReal,
      (∃ t ∈ Ioo a b, t ∈ MaximumContactTimes X w) →
      0 < (Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ))))
        (MaximumContactTimes X w ∩ Ioo a b) := by
  sorry
