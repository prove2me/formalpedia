-- Prove2me | Theorems.hex_8c.hex_f8.Thm_Scott1980_Neighborhood_decodeQPairList_encodeQPairList
-- name    : Scott1980.Neighborhood.decodeQPairList_encodeQPairList
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:51:16.702431+00:00
-- url     : https://prove2.me/theorems/8cf87b62-303e-53c8-9380-44aa2f45dd6a
-- title:
--   Neighborhood: decode QPair List encode QPair List
-- statement:
--   **Exact round trip**: `decodeQPairList (encodeQPairList L) = L` for every `L`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L53-L57
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L53-L57

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.decodeQPairList_encodeQPairList (L : List (ℚ × ℚ)) :
    decodeQPairList (encodeQPairList L) = L := by sorry
