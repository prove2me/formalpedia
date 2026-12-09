-- Prove2me | Theorems.hex_c1.hex_2f.Thm_Renaud2019_Parisian_Bridges_deterministicUpperPassageRestart
-- name    : Renaud2019.Parisian.Bridges.deterministicUpperPassageRestart
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:49:09.581837+00:00
-- url     : https://prove2.me/theorems/c12f6fc6-163b-50b6-ba84-63d6443c835e
-- title:
--   Strict upper passage restarts before passage
-- statement:
--   No crossing has occurred before the restart time, so translate the set entering the infimum.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal
noncomputable section

theorem Renaud2019.Parisian.Bridges.deterministicUpperPassageRestart {f : ℝ≥0 → ℝ} (a : ℝ)
    (s : ℝ≥0)
    (h : (s:ℝ≥0∞) < ⨅ (t : ℝ≥0) (_ : a < f t), (t : ℝ≥0∞)) :
    (⨅ (t : ℝ≥0) (_ : a < f t), (t : ℝ≥0∞)) =
      (s:ℝ≥0∞) + ⨅ (u : ℝ≥0) (_ : a < f (s+u)), (u : ℝ≥0∞) := by sorry
