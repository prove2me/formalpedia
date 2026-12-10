-- Prove2me | Theorems.hex_b5.hex_86.Thm_Strehler2026_values_table
-- name    : Strehler2026.values_table
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:41:40.165296+00:00
-- url     : https://prove2.me/theorems/b586a7af-87e8-59cf-a332-9c6bda328b12
-- title:
--   The values a(9..23), a(25), a(27)
-- statement:
--   a(n) equals ceil(n(2n-1)/3) for n = 9..23, 25, 27: 51, 64, 77, 92, 109, 126, 145, 166, 187, 210, 235, 260, 287, 316, 345, 409, 477.
-- source:
--   M. Strehler, Reversing piles of two cards by adjacent transpositions: values of OEIS A013927 up to n = 27, arXiv:2612.11309v1 (2026), Table in Section 5 and the solutions of Section 5

import Definitions.hex_cc.hex_09.Def_Strehler2026_Defs
import Mathlib

namespace Strehler2026

theorem values_table :
    a 9 = 51 ∧ a 10 = 64 ∧ a 11 = 77 ∧ a 12 = 92 ∧
    a 13 = 109 ∧ a 14 = 126 ∧ a 15 = 145 ∧ a 16 = 166 ∧
    a 17 = 187 ∧ a 18 = 210 ∧ a 19 = 235 ∧ a 20 = 260 ∧
    a 21 = 287 ∧ a 22 = 316 ∧ a 23 = 345 ∧ a 25 = 409 ∧
    a 27 = 477 := by sorry

end Strehler2026
