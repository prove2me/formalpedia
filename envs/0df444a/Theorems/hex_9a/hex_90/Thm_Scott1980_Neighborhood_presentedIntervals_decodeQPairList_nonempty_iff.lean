-- Prove2me | Theorems.hex_9a.hex_90.Thm_Scott1980_Neighborhood_presentedIntervals_decodeQPairList_nonempty_iff
-- name    : Scott1980.Neighborhood.presentedIntervals_decodeQPairList_nonempty_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:12:40.544574+00:00
-- url     : https://prove2.me/theorems/9a90a875-ec0c-5662-bddb-500d5c6b6fdf
-- title:
--   Neighborhood: presented Intervals decode QPair List nonempty iff
-- statement:
--   **`presentedIntervals (decodeQPairList c)` is non-empty iff `qpNonemptyChar c = 1`.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L429-L437
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L429-L437

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.presentedIntervals_decodeQPairList_nonempty_iff (c : ℕ) :
    (presentedIntervals (decodeQPairList c)).Nonempty ↔ qpNonemptyChar c = 1 := by sorry
