-- Prove2me | Theorems.hex_59.hex_10.Thm_Kyprianou_Ch04_exercise45TimeRightDenseV1
-- name    : Kyprianou.Ch04.exercise45TimeRightDenseV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:35:21.220181+00:00
-- url     : https://prove2.me/theorems/5910874e-958a-4287-a07f-2265c3dde49a
-- title:
--   Right-dense countable compact time grid
-- statement:
--   Right-dense countable compact time grid
-- source:
--   Kyprianou (2006), Exercise 4.5 proof auxiliary

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch04.exercise45TimeRightDenseV1
    (T : NNReal) :
    ∃ s : ℕ → NNReal, (∀ j, s j ≤ T) ∧
      (∀ t ≤ T, ∀ ε : ℝ, 0 < ε →
        ∃ j, t ≤ s j ∧ dist (s j) t < ε) := by sorry
