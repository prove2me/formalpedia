-- Prove2me | Theorems.hex_8c.hex_21.Thm_Kyprianou_Ch06_WorkerC3_positiveOccupationAfterNaturalStop
-- name    : Kyprianou.Ch06.WorkerC3.positiveOccupationAfterNaturalStop
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T05:30:55.790003+00:00
-- url     : https://prove2.me/theorems/8c2123ed-037f-533b-9ed1-b590ac397546
-- title:
--   Positive maximum occupation after a natural-filtration stopping time
-- statement:
--   For a lower-irregular Lévy process, its increment path restarted at a finite stopping time in the completed natural filtration almost surely has positive maximum occupation on every positive horizon.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.8; strong Markov property.

import Theorems.hex_1e.hex_a4.Thm_Kyprianou_Ch06_WorkerC3_maximumOccupationRawPathFunctional
import Theorems.hex_65.hex_b8.Thm_Kyprianou_Ch06_WorkerC3_negativeIrregularPositiveOccupationEveryHorizon
import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Theorems.hex_4d.hex_d3.Thm_Kyprianou_Ch06_Bridges_shiftedStoppedCadlagV2
import Theorems.hex_e2.hex_97.Thm_Kyprianou_Ch06_cadlagFromPathRegularity
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Filter Set Topology ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC3.positiveOccupationAfterNaturalStop {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (hirr : IsIrregularFor P X 0 (Iio 0))
    (F : Filtration NNReal inferInstance)
    (hNatural : Kyprianou.Ch03.IsCompletedNaturalFiltration P
      (fun t w => if t = 0 then 0 else X t w) F)
    (τ : Ω → WithTop NNReal) (hτ : IsStoppingTime F τ) :
    ∀ᵐ w ∂P, τ w ≠ ⊤ → ∀ r : NNReal, 0 < r →
      let Y : NNReal → Ω → ℝ := fun u v => X ((τ v).untopD 0 + u) v - X ((τ v).untopD 0) v
      0 < (Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ))))
        ({t | Y t w = runningMaximum Y t w} ∩ Icc 0 r) := by
  sorry
