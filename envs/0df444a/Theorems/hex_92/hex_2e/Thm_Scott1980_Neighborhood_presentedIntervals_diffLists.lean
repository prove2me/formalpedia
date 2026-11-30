-- Prove2me | Theorems.hex_92.hex_2e.Thm_Scott1980_Neighborhood_presentedIntervals_diffLists
-- name    : Scott1980.Neighborhood.presentedIntervals_diffLists
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:51.67845+00:00
-- url     : https://prove2.me/theorems/922e7752-e168-5899-9d54-030c97a486d2
-- title:
--   Neighborhood: presented Intervals diff Lists
-- statement:
--   The Neighborhood construction uses the presented Intervals diff Lists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L214-L221
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L214-L221

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.presentedIntervals_diffLists (L1 L2 : List (ℚ × ℚ)) :
    presentedIntervals (diffLists L1 L2) = presentedIntervals L1 \ presentedIntervals L2 := by sorry
