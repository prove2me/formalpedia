-- Prove2me | Theorems.hex_9f.hex_48.Thm_Scott1980_Neighborhood_presentedIntervals_decodeQPairList_diffCode
-- name    : Scott1980.Neighborhood.presentedIntervals_decodeQPairList_diffCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:15:38.487305+00:00
-- url     : https://prove2.me/theorems/9f489f04-9ad6-5e5a-9d00-52a97ceaf986
-- title:
--   Neighborhood: presented Intervals decode QPair List diff Code
-- statement:
--   **`diffCode` realizes `diffLists` (hence set difference) at the set level.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L366-L372
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L366-L372

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.presentedIntervals_decodeQPairList_diffCode (c1 c2 : ℕ) :
    presentedIntervals (decodeQPairList (diffCode c1 c2))
      = presentedIntervals (decodeQPairList c1) \ presentedIntervals (decodeQPairList c2) := by sorry
