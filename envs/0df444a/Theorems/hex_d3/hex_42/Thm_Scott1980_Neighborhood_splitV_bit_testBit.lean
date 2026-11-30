-- Prove2me | Theorems.hex_d3.hex_42.Thm_Scott1980_Neighborhood_splitV_bit_testBit
-- name    : Scott1980.Neighborhood.splitV_bit_testBit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:21:31.154278+00:00
-- url     : https://prove2.me/theorems/d342186e-256d-5525-828d-aeadc822f130
-- title:
--   Neighborhood: split V bit test Bit
-- statement:
--   The Neighborhood construction uses the split V bit test Bit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L343-L344
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L343-L344

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.splitV_bit_testBit (n : ℕ) : (splitVUpsampled n).testBit (splitVBit n) = true := by sorry
