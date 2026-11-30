-- Prove2me | Theorems.hex_cd.hex_f8.Thm_Scott1980_Neighborhood_mem_decodeQPairList_diffCode
-- name    : Scott1980.Neighborhood.mem_decodeQPairList_diffCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:12:24.733039+00:00
-- url     : https://prove2.me/theorems/cdf8401b-61d0-545d-9282-fa19d5e72961
-- title:
--   Neighborhood: mem decode QPair List diff Code
-- statement:
--   The Neighborhood construction uses the mem decode QPair List diff Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L348-L353
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L348-L353

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.mem_decodeQPairList_diffCode (c1 c2 : ℕ) (p : ℚ × ℚ) :
    p ∈ decodeQPairList (diffCode c1 c2) ↔ ∃ y ∈ decodeList c1, p ∈ decodeQPairList (diffAllCode y c2) := by sorry
