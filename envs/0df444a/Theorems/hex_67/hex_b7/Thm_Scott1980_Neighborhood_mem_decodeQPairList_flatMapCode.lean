-- Prove2me | Theorems.hex_67.hex_b7.Thm_Scott1980_Neighborhood_mem_decodeQPairList_flatMapCode
-- name    : Scott1980.Neighborhood.mem_decodeQPairList_flatMapCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:56:35.430058+00:00
-- url     : https://prove2.me/theorems/67b72366-515c-5233-ad8c-628a8a006df7
-- title:
--   Neighborhood: mem decode QPair List flat Map Code
-- statement:
--   **`flatMapCode`'s membership correctness, lifted to `decodeQPairList`.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L255-L266
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L255-L266

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.mem_decodeQPairList_flatMapCode (f : ℕ → ℕ) (x c : ℕ) (p : ℚ × ℚ) :
    p ∈ decodeQPairList (flatMapCode f x c) ↔ ∃ y ∈ decodeList c, p ∈ decodeQPairList (f (Nat.pair x y)) := by sorry
