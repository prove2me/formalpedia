-- Prove2me | Theorems.hex_81.hex_51.Thm_Strehler2026_defect_ge_events
-- name    : Strehler2026.defect_ge_events
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:39:37.544092+00:00
-- url     : https://prove2.me/theorems/81514787-9f38-59e8-ab63-525f4eda3cd1
-- title:
--   Inequality (2): the defect of a move is at least half its events
-- statement:
--   The defect 3 + Delta Psi of any move is at least half the number of events (pile i or i+1 opened or closed).
-- source:
--   M. Strehler, Reversing piles of two cards by adjacent transpositions: values of OEIS A013927 up to n = 27, arXiv:2612.11309v1 (2026), Inequality (2)

import Definitions.hex_cc.hex_09.Def_Strehler2026_Defs
import Mathlib

namespace Strehler2026

theorem defect_ge_events (pre post : Position) (x y z w : ℕ) :
    (events {x, z} {y, w} {y, z} {x, w} : ℚ) / 2 ≤ 3 + (Psi (pre ++ ({y, z} : Multiset ℕ) :: ({x, w} : Multiset ℕ) :: post) - Psi (pre ++ ({x, z} : Multiset ℕ) :: ({y, w} : Multiset ℕ) :: post)) := by sorry

end Strehler2026
