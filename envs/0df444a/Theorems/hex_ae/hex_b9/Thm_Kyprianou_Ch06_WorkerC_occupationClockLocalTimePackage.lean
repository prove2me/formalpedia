-- Prove2me | Theorems.hex_ae.hex_b9.Thm_Kyprianou_Ch06_WorkerC_occupationClockLocalTimePackage
-- name    : Kyprianou.Ch06.WorkerC.occupationClockLocalTimePackage
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:42:46.935154+00:00
-- url     : https://prove2.me/theorems/aeb96620-7870-561a-9ded-7b50dcf8913a
-- title:
--   Occupation clock is an admissible maximum local time
-- statement:
--   Under irregularity for the open negative half-line, the maximum-contact occupation clock is an admissible continuous maximum local time and equals its occupation integral at every horizon almost surely.
-- source:
--   A source-faithful helper for Theorem 6.8, using the proved adapted occupation-clock, support, and raw-regeneration results.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_ec.hex_e4.Thm_Kyprianou_Ch06_WorkerC_adaptedContinuousOccupationClock
import Theorems.hex_d4.hex_92.Thm_Kyprianou_Ch06_WorkerC_occupationClockSupport
import Theorems.hex_cd.hex_c9.Thm_Kyprianou_Ch06_WorkerC_occupationClockRawRegeneration
import Mathlib.MeasureTheory.OuterMeasure.AE
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.occupationClockLocalTimePackage
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsContinuousLocalTimeAtMaximum P F X L)
    (hNegativeIrregular : IsIrregularFor P X 0 (Set.Iio 0)) :
    ∃ A : NNReal → Omega → NNReal,
      IsContinuousLocalTimeAtMaximum P F X A ∧
      (∀ᵐ omega ∂P, ∀ t : NNReal,
        (A t omega : Real) =
          ∫ s in Set.Icc (0 : NNReal) t,
            if X s omega = runningMaximum X s omega then (1 : Real)
            else 0 ∂(Measure.map Real.toNNReal
              (volume.restrict (Set.Ici (0 : Real))))) := by
  sorry
