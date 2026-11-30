-- Prove2me | Theorems.hex_88.hex_94.Thm_Scott1980_Neighborhood_decodeRat_oneCode
-- name    : Scott1980.Neighborhood.decodeRat_oneCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:50:07.505133+00:00
-- url     : https://prove2.me/theorems/8894e086-15fa-5444-8494-a3fc58f256b5
-- title:
--   Neighborhood: decode Rat one Code
-- statement:
--   The Neighborhood construction uses the decode Rat one Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L231-L232
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L231-L232

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.decodeRat_oneCode : decodeRat oneCode = 1 := by sorry
