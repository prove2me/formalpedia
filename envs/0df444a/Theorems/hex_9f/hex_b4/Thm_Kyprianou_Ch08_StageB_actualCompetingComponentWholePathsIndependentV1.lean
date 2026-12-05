-- Prove2me | Theorems.hex_9f.hex_b4.Thm_Kyprianou_Ch08_StageB_actualCompetingComponentWholePathsIndependentV1
-- name    : Kyprianou.Ch08.StageB.actualCompetingComponentWholePathsIndependentV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:49:07.317086+00:00
-- url     : https://prove2.me/theorems/9fb40c55-9730-5e98-ac7c-4987f5ed0b59
-- title:
--   The actual competing Lévy component paths are independent
-- statement:
--   Independent finite observations imply independence of the entire original component paths for the cylinder sigma-algebra.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_51.hex_b9.Thm_Kyprianou_Ch08_StageB_originalSpectrallyNegativeComponentAvramRepresentativeV1
import Theorems.hex_99.hex_f3.Thm_Kyprianou_Ch08_StageB_actualComponentsIndependentFiniteObservationsV1
import Theorems.hex_88.hex_b0.Thm_Kyprianou_Ch08_StageB_independentFiniteObservationsGiveWholePathsV1
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Cylinders

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.actualCompetingComponentWholePathsIndependentV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (n : ℕ) (C : CompetingRiskPathData Ω n)
    (triples : Fin n → ProbabilityTheory.LevyKhintchineTriple)
    (hC : HasIndependentCompetingLevyComponents P n C D triples) :
    iIndepFun (fun i w t => C.component i t w) P := by sorry
