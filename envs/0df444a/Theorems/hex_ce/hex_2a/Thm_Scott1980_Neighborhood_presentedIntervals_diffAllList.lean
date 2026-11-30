-- Prove2me | Theorems.hex_ce.hex_2a.Thm_Scott1980_Neighborhood_presentedIntervals_diffAllList
-- name    : Scott1980.Neighborhood.presentedIntervals_diffAllList
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:39.174258+00:00
-- url     : https://prove2.me/theorems/ce2ae1f5-77ee-52b1-b88e-38c3dc117881
-- title:
--   Neighborhood: presented Intervals diff All List
-- statement:
--   The Neighborhood construction uses the presented Intervals diff All List property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L204-L208
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L204-L208

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.presentedIntervals_diffAllList (p : ℚ × ℚ) (L2 : List (ℚ × ℚ)) :
    presentedIntervals (diffAllList p L2) = Set.Ico p.1 p.2 \ presentedIntervals L2 := by sorry
