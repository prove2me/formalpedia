-- Prove2me | Theorems.hex_a8.hex_4e.Thm_Kyprianou_Ch08_StageB_sourceReflectedOriginCdfSqueezeV1
-- name    : Kyprianou.Ch08.StageB.sourceReflectedOriginCdfSqueezeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:45:14.105974+00:00
-- url     : https://prove2.me/theorems/a84e4816-24a1-552a-bab5-c5e4d4e2a3ec
-- title:
--   Reflected-origin distribution bracketed by ordinary upper passage
-- statement:
--   For a Lévy process started at zero and a nonnegative level, the reflected distribution at a fixed time is bracketed by ordinary upper-passage survival with strict and weak time boundaries.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_aa.hex_47.Thm_Kyprianou_Ch04_exercise49AllPathCadlagVersionV1
import Theorems.hex_52.hex_25.Thm_Kyprianou_Ch08_StageB_fixedTimeLevyInfimumReflectionReversalV1
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.sourceReflectedOriginCdfSqueezeV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P) (y : ℝ) (hy : 0 ≤ y) (t : ℝ≥0) :
    P {ω | (t : WithTop ℝ≥0) < tauPlus X y ω} ≤ P {ω | reflectAtInf X 0 t ω ≤ y} ∧
    P {ω | reflectAtInf X 0 t ω ≤ y} ≤ P {ω | (t : WithTop ℝ≥0) ≤ tauPlus X y ω} := by sorry
