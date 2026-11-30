-- Prove2me | Theorems.hex_9c.hex_62.Thm_Scott1980_Neighborhood_primrec_splitVRight
-- name    : Scott1980.Neighborhood.primrec_splitVRight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:33:26.782319+00:00
-- url     : https://prove2.me/theorems/9c6230e6-4cf9-5862-b3cf-64828e4c6b8d
-- title:
--   Neighborhood: primrec split VRight
-- statement:
--   The Neighborhood construction uses the primrec split VRight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L306-L312
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L306-L312

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.primrec_splitVRight : Nat.Primrec splitVRight := by sorry
