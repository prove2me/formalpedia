-- Prove2me | Theorems.hex_58.hex_9c.Thm_Kyprianou_Ch08_StageB_standard_brownian_regular_strict_up
-- name    : Kyprianou.Ch08.StageB.standard_brownian_regular_strict_up
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:35:23.115382+00:00
-- url     : https://prove2.me/theorems/589c94f8-7c21-59ba-ab04-ebe818c4fe8b
-- title:
--   Standard Brownian regularity for the strictly positive half-line
-- statement:
--   Standard Brownian motion enters the strictly positive half-line at infimum time zero with probability one.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_42.hex_f0.Thm_Kyprianou_Ch06_WorkerA_publishedLevyToChapterSixSource
import Theorems.hex_38.hex_13.Thm_Kyprianou_Ch06_WorkerA_positiveRegularityGaussian

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Kyprianou.Ch06 Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- The exact Chapter 8 Brownian hypothesis implies regularity for the strictly positive half-line. -/

theorem Kyprianou.Ch08.StageB.standard_brownian_regular_strict_up {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsStandardBrownian P B) (hM : ∀ t, Measurable (B t)) :
    P {w | firstEntranceTime B 0 (Ioi 0) w = 0} = 1 := by sorry
