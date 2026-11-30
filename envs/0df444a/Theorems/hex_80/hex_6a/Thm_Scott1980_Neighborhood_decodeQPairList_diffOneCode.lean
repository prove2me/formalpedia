-- Prove2me | Theorems.hex_80.hex_6a.Thm_Scott1980_Neighborhood_decodeQPairList_diffOneCode
-- name    : Scott1980.Neighborhood.decodeQPairList_diffOneCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:56.291183+00:00
-- url     : https://prove2.me/theorems/806a8829-999f-5e5a-8b58-ee02569360d4
-- title:
--   Neighborhood: decode QPair List diff One Code
-- statement:
--   The Neighborhood construction uses the decode QPair List diff One Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L247-L252
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L247-L252

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.decodeQPairList_diffOneCode (qc pc : ℕ) :
    decodeQPairList (diffOneCode (Nat.pair qc pc)) = diffOneList (decodeRatPair pc) (decodeRatPair qc) := by sorry
