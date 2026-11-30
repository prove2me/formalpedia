-- Prove2me | Theorems.hex_4c.hex_85.Thm_Scott1980_Neighborhood_Exercise824_pair_bot_bot
-- name    : Scott1980.Neighborhood.Exercise824.pair_bot_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:02:36.806267+00:00
-- url     : https://prove2.me/theorems/4c85f872-8e1c-5b74-a8ea-6994ee8d795e
-- title:
--   Exercise824: pair bot bot
-- statement:
--   The Exercise824 construction uses the pair bot bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise824.lean#L156-L168
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise824.lean#L156-L168

import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_94.hex_3a.Def_Scott1980_Neighborhood_Exercise824
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6 Exercise823
open Scott1980.Neighborhood.Exercise824
variable {α : Type} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.Exercise824.pair_bot_bot : pair ((funSpace E E).bot) ((funSpace E E).bot) = (PairSpace (E := E)).bot := by sorry
