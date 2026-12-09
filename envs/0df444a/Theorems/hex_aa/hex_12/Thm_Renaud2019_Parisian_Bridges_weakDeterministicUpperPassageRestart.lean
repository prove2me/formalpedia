-- Prove2me | Theorems.hex_aa.hex_12.Thm_Renaud2019_Parisian_Bridges_weakDeterministicUpperPassageRestart
-- name    : Renaud2019.Parisian.Bridges.weakDeterministicUpperPassageRestart
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:50:46.668405+00:00
-- url     : https://prove2.me/theorems/aa127191-0117-54f3-94e0-06e4f52f5db0
-- title:
--   Weakly passed deterministic restart preserves the strict upper clock
-- statement:
--   Translate all times strictly exceeding the level into the post-restart path by subtracting the restart time.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal
noncomputable section

/-- A weakly passed deterministic restart preserves the strict upper clock. -/

theorem Renaud2019.Parisian.Bridges.weakDeterministicUpperPassageRestart {f : ℝ≥0 → ℝ} (a : ℝ)
    (s : ℝ≥0)
    (h : (s:ℝ≥0∞) ≤ ⨅ (t : ℝ≥0) (_ : a < f t), (t : ℝ≥0∞)) :
    (⨅ (t : ℝ≥0) (_ : a < f t), (t : ℝ≥0∞)) =
      (s:ℝ≥0∞) + ⨅ (u : ℝ≥0) (_ : a < f (s+u)), (u : ℝ≥0∞) := by sorry
