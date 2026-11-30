-- Prove2me | Theorems.hex_52.hex_06.Thm_Kyprianou_Ch04_exercise45CutoffRightDenseV1
-- name    : Kyprianou.Ch04.exercise45CutoffRightDenseV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:35:24.237697+00:00
-- url     : https://prove2.me/theorems/5206dda5-2b6d-42c4-82f8-7acaec08e7d2
-- title:
--   Right-dense countable cutoff grid
-- statement:
--   Right-dense countable cutoff grid
-- source:
--   Kyprianou (2006), Exercise 4.5 proof auxiliary

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch04.exercise45CutoffRightDenseV1
    (b : ℝ) (hb : 0 < b) :
    ∃ r : ℕ → ℝ, (∀ i, 0 < r i ∧ r i < b) ∧
      (∀ a : ℝ, 0 < a → a < b → ∀ ε : ℝ, 0 < ε →
        ∃ i, a ≤ r i ∧ dist (r i) a < ε) := by sorry
