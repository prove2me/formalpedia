-- Prove2me | Theorems.hex_82.hex_28.Thm_Strehler2026_lower_bound_a
-- name    : Strehler2026.lower_bound_a
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:40:18.82775+00:00
-- url     : https://prove2.me/theorems/8228d1be-e433-5672-a7c6-61a983266318
-- title:
--   Theorem 3 for a(n)
-- statement:
--   For n >= 2, if the puzzle is solvable then n(2n-1) <= 3 a(n).
-- source:
--   M. Strehler, Reversing piles of two cards by adjacent transpositions: values of OEIS A013927 up to n = 27, arXiv:2612.11309v1 (2026), Theorem 3

import Definitions.hex_cc.hex_09.Def_Strehler2026_Defs
import Mathlib

namespace Strehler2026

theorem lower_bound_a (n : ℕ) (hn : 2 ≤ n) (hs : ∃ k, ReachIn k (start n) (goal n)) :
    n * (2 * n - 1) ≤ 3 * a n := by sorry

end Strehler2026
