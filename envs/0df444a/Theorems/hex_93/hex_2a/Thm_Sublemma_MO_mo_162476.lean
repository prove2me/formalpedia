-- Prove2me | Theorems.hex_93.hex_2a.Thm_Sublemma_MO_mo_162476
-- name    : Sublemma.MO.mo_162476
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:35:31.597601+00:00
-- url     : https://prove2.me/theorems/932ae4a6-8187-5f78-a13f-e4ecb30b99cf
-- title:
--   MathOverflow 162476: number cubes with consecutive line sums
-- statement:
--   # MathOverflow 162476: number cubes with consecutive line sums
--
--   Source: https://mathoverflow.net/questions/162476
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
--
--   The question asks for integers placed in an n x n x n array so that all 3 n^2 line sums
--   (sums along the axis-parallel lines) are consecutive integers. For n = 2 it gives the example
--   whose cell (i, j) holds the pair (a_ij0, a_ij1): (0,4) (0,6) / (1,4) (2,5).
--
--   Formalization notes:
--   * This formalizes only that n = 2 example, not the general problem: the 12 line sums of the array
--     with entries `cube i j k` (i, j the row and column of the displayed 2 x 2 grid, k the position in
--     the pair) are pairwise distinct and are exactly the integers 0, 1, ..., 11.
--   * A line is given by an axis `d` and the two fixed coordinates `u`, `v` (in increasing axis order
--     of the remaining two axes); its sum runs over the free coordinate.
-- source:
--   https://mathoverflow.net/questions/162476

import Mathlib
import Definitions.hex_34.hex_dd.Def_Sublemma_Rem_mo_162476

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_162476 :
    Function.Injective lineSum ∧ Finset.univ.image lineSum = Finset.Icc (0 : ℤ) 11 := by sorry
end Sublemma.MO
