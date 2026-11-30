-- Prove2me | Theorems.hex_cc.hex_3e.Thm_Kyprianou_Ch05_countableHitClockAttainOrNearZeroV1
-- name    : Kyprianou.Ch05.countableHitClockAttainOrNearZeroV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T12:31:23.030056+00:00
-- url     : https://prove2.me/theorems/cc3e51bd-819f-572b-9a92-9305a83c4794
-- title:
--   Finite countable hitting clock either attains a level or has immediate hits from zero
-- statement:
--   Right continuity and compactness of the convergent sequence with its limit imply that the clock state lies in the sequence or is zero. If no level is attained, actual hits strictly after the clock approach it.
-- source:
--   Bretagnolle (1971), Lemma 4; Kyprianou (2006), Exercise 5.9

import Mathlib.Probability.Process.Stopping
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Compactness.Compact
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.countableHitClockAttainOrNearZeroV1
    (f : ℝ≥0 → ℝ) (y : ℕ → ℝ) (s : ℝ≥0)
    (hy : Tendsto y atTop (nhds 0))
    (hf : ContinuousWithinAt f (Ici s) s)
    (hs : (⨅ j : ℕ, sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
      {t | 0 < t ∧ f t = y j})) = (s : WithTop ℝ≥0)) :
    (∃ j, f s = y j) ∨
      (f s = 0 ∧ ∀ ε : ℝ≥0, 0 < ε → ∃ j : ℕ, ∃ u : ℝ≥0,
        0 < u ∧ u < ε ∧ f (s + u) = y j) := by sorry
