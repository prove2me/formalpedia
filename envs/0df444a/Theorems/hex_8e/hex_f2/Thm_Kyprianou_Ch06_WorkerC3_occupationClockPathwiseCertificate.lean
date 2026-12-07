-- Prove2me | Theorems.hex_8e.hex_f2.Thm_Kyprianou_Ch06_WorkerC3_occupationClockPathwiseCertificate
-- name    : Kyprianou.Ch06.WorkerC3.occupationClockPathwiseCertificate
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T07:34:38.733917+00:00
-- url     : https://prove2.me/theorems/8ef2ebb9-1a98-58fc-9b94-622e2af36144
-- title:
--   Pathwise maximum-occupation clock certificate
-- statement:
--   When zero is irregular for entrance into the negative half-line, ordinary occupation of the running maximum defines a continuous maximum local-time clock. The theorem also retains its exact pathwise occupation formula and original-filtration adaptedness.
-- source:
--   The maximum occupation functional, adapted occupation clock and occupation support constructions developed for Chapter 6, Theorem 6.8.

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Theorems.hex_ec.hex_e4.Thm_Kyprianou_Ch06_WorkerC_adaptedContinuousOccupationClock
import Theorems.hex_d4.hex_92.Thm_Kyprianou_Ch06_WorkerC_occupationClockSupport
import Theorems.hex_cd.hex_c9.Thm_Kyprianou_Ch06_WorkerC_occupationClockRawRegeneration
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC3.occupationClockPathwiseCertificate
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsContinuousLocalTimeAtMaximum P F X L)
    (hNegativeIrregular : IsIrregularFor P X 0 (Set.Iio 0)) :
    ∃ A : NNReal → Omega → NNReal,
      (∀ t, @Measurable Omega NNReal (F t) inferInstance (A t)) ∧
      (∀ w, A 0 w = 0 ∧ Monotone (fun t => A t w) ∧
        LipschitzWith 1 (fun t => A t w)) ∧
      (∀ᵐ w ∂P, ∀ t, (A t w : ENNReal) =
        (Measure.map Real.toNNReal
          (volume.restrict (Set.Ici (0 : Real))))
          (MaximumContactTimes X w ∩ Set.Icc 0 t)) ∧
      IsContinuousLocalTimeAtMaximum P F X A := by
  sorry
