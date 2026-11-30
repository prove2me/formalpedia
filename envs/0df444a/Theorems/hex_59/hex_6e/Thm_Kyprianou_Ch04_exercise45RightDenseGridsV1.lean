-- Prove2me | Theorems.hex_59.hex_6e.Thm_Kyprianou_Ch04_exercise45RightDenseGridsV1
-- name    : Kyprianou.Ch04.exercise45RightDenseGridsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:16:24.236968+00:00
-- url     : https://prove2.me/theorems/596e47ed-a898-4bf1-a7c8-d639ac9cbc02
-- title:
--   Countable right-dense grids on the cutoff and time intervals
-- statement:
--   Enumerate rational values, clip to the cutoff interval and compact physical time horizon, and use rational density from the right.
-- source:
--   Kyprianou (2006), Exercise 4.5 proof auxiliary

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch04.exercise45RightDenseGridsV1
    (b : ℝ) (hb : 0 < b) (T : NNReal) :
    ∃ (r : ℕ → ℝ) (s : ℕ → NNReal),
      (∀ i, 0 < r i ∧ r i < b) ∧ (∀ j, s j ≤ T) ∧
      (∀ a : ℝ, 0 < a → a < b → ∀ ε : ℝ, 0 < ε →
        ∃ i, a ≤ r i ∧ dist (r i) a < ε) ∧
      (∀ t ≤ T, ∀ ε : ℝ, 0 < ε →
        ∃ j, t ≤ s j ∧ dist (s j) t < ε) := by sorry
