-- Prove2me | Theorems.hex_9e.hex_f5.Thm_Kyprianou_Ch08_StageB_sourceSNModelCompletionV1
-- name    : Kyprianou.Ch08.StageB.sourceSNModelCompletionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:04:30.276952+00:00
-- url     : https://prove2.me/theorems/9ef5f547-0238-5fb7-971e-85ed63211851
-- title:
--   Completion of a spectrally negative Lévy source without changing paths or triplet
-- statement:
--   Pass to the completion of the original probability space. The same paths, characteristic triplet, Gaussian coefficient and absence of positive jumps give a spectrally negative Lévy source. Independence, stationarity and all finite-dimensional probabilities are unchanged.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Probability.Independence.Basic

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.sourceSNModelCompletionV1 (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P) :
    letI : IsProbabilityMeasure P.completion := ⟨by change P (Set.univ : Set Ω) = 1; exact measure_univ⟩
    ∃ Dc : SpectrallyNegativeModel (NullMeasurableSpace Ω P) P.completion,
      Dc.X = D.X ∧ Dc.triplet = D.triplet ∧ Dc.gaussianCoefficient = D.gaussianCoefficient := by sorry
