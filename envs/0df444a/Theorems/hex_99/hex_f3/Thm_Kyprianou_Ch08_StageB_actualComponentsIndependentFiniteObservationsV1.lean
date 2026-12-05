-- Prove2me | Theorems.hex_99.hex_f3.Thm_Kyprianou_Ch08_StageB_actualComponentsIndependentFiniteObservationsV1
-- name    : Kyprianou.Ch08.StageB.actualComponentsIndependentFiniteObservationsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:47:21.493769+00:00
-- url     : https://prove2.me/theorems/99f3954b-5081-5b3f-92ba-12990012ec97
-- title:
--   Independent finite observations of the actual labelled components
-- statement:
--   The supplied finite observation law implies independent random vectors for the individual components.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FunProp

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.actualComponentsIndependentFiniteObservationsV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (n m : ℕ) (C : CompetingRiskPathData Ω n)
    (triples : Fin n → LevyKhintchineTriple)
    (h : HasIndependentCompetingLevyComponents P n C D triples) (ts : Fin m → ℝ≥0) :
    iIndepFun (fun (i : Fin n) (w : Ω) (j : Fin m) => C.component i (ts j) w) P := by sorry
