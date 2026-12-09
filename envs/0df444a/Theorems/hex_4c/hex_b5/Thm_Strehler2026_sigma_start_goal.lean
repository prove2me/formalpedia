-- Prove2me | Theorems.hex_4c.hex_b5.Thm_Strehler2026_sigma_start_goal
-- name    : Strehler2026.sigma_start_goal
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:40:55.212716+00:00
-- url     : https://prove2.me/theorems/4cb5fd43-180e-586c-92c0-b2e39d133679
-- title:
--   The renaming sigma exchanges start and goal
-- statement:
--   Renaming every card v to n+1-v turns the start into the goal and the goal into the start.
-- source:
--   M. Strehler, Reversing piles of two cards by adjacent transpositions: values of OEIS A013927 up to n = 27, arXiv:2612.11309v1 (2026), Section 3, before Lemma 9

import Definitions.hex_cc.hex_09.Def_Strehler2026_Defs
import Mathlib

namespace Strehler2026

theorem sigma_start_goal (n : ℕ) : sigma n (start n) = goal n ∧ sigma n (goal n) = start n := by sorry

end Strehler2026
