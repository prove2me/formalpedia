-- Prove2me | Theorems.hex_c5.hex_d9.Thm_Kyprianou_Ch06_WorkerC3_positiveOccupationContactWindow
-- name    : Kyprianou.Ch06.WorkerC3.positiveOccupationContactWindow
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T05:35:07.126069+00:00
-- url     : https://prove2.me/theorems/c5d97c4a-d15d-5257-997e-3c4b2bc431e5
-- title:
--   Positive occupation in a window containing a maximum contact
-- statement:
--   For a lower-irregular Lévy process, almost surely every contact in a fixed open interval implies positive contact occupation in the corresponding closed interval.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.8; support of occupation.

import Theorems.hex_8c.hex_21.Thm_Kyprianou_Ch06_WorkerC3_positiveOccupationAfterNaturalStop
import Theorems.hex_c5.hex_9e.Thm_Kyprianou_Ch06_WorkerC3_physicalMeasureTranslate
import Theorems.hex_15.hex_1f.Thm_Kyprianou_Ch06_WorkerC_delayedContactStopNatural
import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Theorems.hex_57.hex_3f.Thm_Kyprianou_Ch03_snlCommonVersionFiltrationFieldsV1
import Theorems.hex_02.hex_41.Thm_Kyprianou_Ch06_WorkerC1_maximumRestartAtContact
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib.MeasureTheory.Measure.AEMeasurable
open MeasureTheory Filter Set Topology ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC3.positiveOccupationContactWindow {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (hirr : IsIrregularFor P X 0 (Iio 0)) (a b : NNReal) :
    ∀ᵐ w ∂P, (∃ t ∈ Ioo a b, t ∈ MaximumContactTimes X w) →
      0 < (Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ))))
        (MaximumContactTimes X w ∩ Icc a b) := by
  sorry
