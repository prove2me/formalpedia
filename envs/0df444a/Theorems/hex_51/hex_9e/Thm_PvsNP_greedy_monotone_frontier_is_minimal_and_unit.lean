-- Prove2me | Theorems.hex_51.hex_9e.Thm_PvsNP_greedy_monotone_frontier_is_minimal_and_unit
-- name    : PvsNP.greedy_monotone_frontier_is_minimal_and_unit
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T17:26:14.949726+00:00
-- url     : https://prove2.me/theorems/519e09a1-5173-5709-8b89-ecc89caa4829
-- title:
--   The least monotone feasible reference rises by at most one
-- statement:
--   Given finite lower requirements at each time, take the running maximum of all requirements and a starting floor. This is at most every nondecreasing feasible reference. If every new requirement is at most one more than some requirement at the previous time, the running maximum stays unchanged or increases by one per step.
-- source:
--   The least nondecreasing majorant of finite time-varying lower requirements, applied to oriented native tape windows.

import Mathlib

theorem PvsNP.greedy_monotone_frontier_is_minimal_and_unit (initial : ℤ) (required : ℕ → List ℤ) (center : ℕ → ℤ)
    (nondecreasing : Monotone center) (initialFit : initial ≤ center 0)
    (fit : ∀ t x, x ∈ required t → x ≤ center t)
    (unit : ∀ t x, x ∈ required (t + 1) → ∃ y ∈ required t, x ≤ y + 1) :
    let frontier := fun t => (List.range (t + 1)).foldl
      (fun best i => (required i).foldr max best) initial
    ∀ t, frontier t ≤ center t ∧
      (frontier (t + 1) = frontier t ∨ frontier (t + 1) = frontier t + 1) := by sorry
