-- Prove2me | Theorems.hex_79.hex_a5.Thm_Scott1980_Neighborhood_a_bot
-- name    : Scott1980.Neighborhood.a_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:58:22.176716+00:00
-- url     : https://prove2.me/theorems/79a5ab63-d5f8-5919-b550-8a46fa77525b
-- title:
--   Neighborhood: a bot
-- statement:
--   The Neighborhood construction uses the a bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example84.lean#L286-L291
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example84.lean#L286-L291

import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_f1.hex_29.Def_Scott1980_Neighborhood_Example84
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ApproximableMap₂
variable {α : Type*} {D : NeighborhoodSystem α}
variable (u : D.Element) (hu : u ≠ D.bot)

theorem Scott1980.Neighborhood.a_bot : (a u).toElementMap D.bot = D.bot := by sorry
