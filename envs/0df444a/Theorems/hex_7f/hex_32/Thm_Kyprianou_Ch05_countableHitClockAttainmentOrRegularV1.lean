-- Prove2me | Theorems.hex_7f.hex_32.Thm_Kyprianou_Ch05_countableHitClockAttainmentOrRegularV1
-- name    : Kyprianou.Ch05.countableHitClockAttainmentOrRegularV1
-- status  : Open
-- author  : @WillR
-- created : 2026-11-28T12:19:53.28332+00:00
-- url     : https://prove2.me/theorems/7f329bf3-be61-5402-8c2b-e0308f051a2a
-- title:
--   Finite countable hitting clocks either attain a level or restart regularly
-- statement:
--   Right continuity at the positive finite infimum and compactness of the convergent level sequence with its limit give attainment at a listed level or at zero. In the latter case arbitrarily early strict future hits imply a zero restart infimum.
-- source:
--   Bretagnolle (1971), Lemma 4; Kyprianou (2006), Exercise 5.9

import Mathlib.Probability.Process.Stopping
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.MonotoneConvergence
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.countableHitClockAttainmentOrRegularV1
    (f : ℝ≥0 → ℝ) (hf : ∀ t, ContinuousWithinAt f (Ici t) t)
    (y : ℕ → ℝ) (hy : ∀ n, y n ≠ 0) (hy0 : Tendsto y atTop (nhds 0)) :
    let T := ⨅ j : ℕ, sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) ''
      {t | 0 < t ∧ f t = y j})
    T ≠ ⊤ → 0 < T →
    (∃ j, f T.toNNReal = y j) ∨
      (f T.toNNReal = 0 ∧
        (⨅ j : ℕ, sInf ((fun u : ℝ≥0 => (u : ℝ≥0∞)) ''
          {u | 0 < u ∧ f (T.toNNReal + u) = y j})) = 0) := by sorry
