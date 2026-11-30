-- Prove2me | Theorems.hex_d1.hex_d6.Thm_Scott1980_Neighborhood_primrec_splitVMinLevel
-- name    : Scott1980.Neighborhood.primrec_splitVMinLevel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:21:31.191036+00:00
-- url     : https://prove2.me/theorems/d1d639a3-81b2-5fd3-935c-440503f8a189
-- title:
--   Neighborhood: primrec split VMin Level
-- statement:
--   The Neighborhood construction uses the primrec split VMin Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L223-L229
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L223-L229

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.primrec_splitVMinLevel : Nat.Primrec splitVMinLevel := by sorry
