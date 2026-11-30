-- Prove2me | Theorems.hex_a9.hex_05.Thm_Scott1980_Neighborhood_splitU_mid_lt
-- name    : Scott1980.Neighborhood.splitU_mid_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:03:51.993833+00:00
-- url     : https://prove2.me/theorems/a905db78-8b15-5ea7-b877-27adbf41a9a3
-- title:
--   Neighborhood: split U mid lt
-- statement:
--   The Neighborhood construction uses the split U mid lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L239-L246
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L239-L246

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.splitU_mid_lt (n : ℕ) :
    decodeRat (splitMidCode n) < (decodeRatPair (firstElemCode (canonCode n))).2 := by sorry
