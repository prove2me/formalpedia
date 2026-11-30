-- Prove2me | Theorems.hex_72.hex_ab.Thm_Scott1980_Neighborhood_presentedIntervals_diffOneList
-- name    : Scott1980.Neighborhood.presentedIntervals_diffOneList
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:29.288587+00:00
-- url     : https://prove2.me/theorems/72ab0d30-b6ef-5fce-be29-e9d7f1ffcc5e
-- title:
--   Neighborhood: presented Intervals diff One List
-- statement:
--   The Neighborhood construction uses the presented Intervals diff One List property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L171-L175
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L171-L175

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.presentedIntervals_diffOneList (p q : ℚ × ℚ) :
    presentedIntervals (diffOneList p q) = Set.Ico p.1 p.2 \ Set.Ico q.1 q.2 := by sorry
