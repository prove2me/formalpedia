-- Prove2me | Theorems.hex_52.hex_25.Thm_Kyprianou_Ch08_StageB_fixedTimeLevyInfimumReflectionReversalV1
-- name    : Kyprianou.Ch08.StageB.fixedTimeLevyInfimumReflectionReversalV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:33:01.240298+00:00
-- url     : https://prove2.me/theorems/52251c2e-cc15-5b54-b551-f0472fa0647f
-- title:
--   Fixed-time reversal exchanges infimum reflection and running supremum
-- statement:
--   At each fixed positive horizon, the probability that every backward increment from the terminal value is below a level equals the probability that every forward path value is below that level, for a Lévy process with measurable right-continuous sample paths.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Theorems.hex_8a.hex_c9.Thm_Kyprianou_Ch03_rawReversalFiniteCylinderV1
import Theorems.hex_2b.hex_ac.Thm_Kyprianou_Ch08_StageB_rightContinuousBoundFromDenseSamplesAndTerminalV1
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.fixedTimeLevyInfimumReflectionReversalV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P) (hXm : ∀ t, Measurable (X t))
    (hRc : ∀ ω t, ContinuousWithinAt (fun s => X s ω) (Ici t) t)
    (T : ℝ≥0) (hT : 0 < T) (y : ℝ) :
    P {ω | ∀ s : ℝ≥0, s ≤ T → X T ω - X s ω ≤ y} =
      P {ω | ∀ s : ℝ≥0, s ≤ T → X s ω ≤ y} := by sorry
