-- Prove2me | Theorems.hex_4b.hex_10.Thm_Scott1980_Neighborhood_splitV_bit_lt
-- name    : Scott1980.Neighborhood.splitV_bit_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:21:45.615165+00:00
-- url     : https://prove2.me/theorems/4b10fb04-15dd-51ca-848e-8dbea81e6dc3
-- title:
--   Neighborhood: split V bit lt
-- statement:
--   The Neighborhood construction uses the split V bit lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L340-L341
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L340-L341

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.splitV_bit_lt (n : ℕ) : splitVBit n < 2 ^ (splitVMinLevel n + 1) := by sorry
