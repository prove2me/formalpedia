-- Prove2me | Theorems.hex_75.hex_e1.Thm_Scott1980_Neighborhood_decodeRat_zeroCode
-- name    : Scott1980.Neighborhood.decodeRat_zeroCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:50:07.208376+00:00
-- url     : https://prove2.me/theorems/75e14a63-eaed-5502-a55b-87525e02b684
-- title:
--   Neighborhood: decode Rat zero Code
-- statement:
--   The Neighborhood construction uses the decode Rat zero Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L228-L229
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L228-L229

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.decodeRat_zeroCode : decodeRat zeroCode = 0 := by sorry
