-- Prove2me | Theorems.hex_a1.hex_e2.Thm_Scott1980_Neighborhood_a_of_ne_bot
-- name    : Scott1980.Neighborhood.a_of_ne_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:00:57.857914+00:00
-- url     : https://prove2.me/theorems/a1e2a285-6023-493d-95c4-decc39a616c2
-- title:
--   Neighborhood: a of ne bot
-- statement:
--   The Neighborhood construction uses the a of ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example84.lean#L293-L302
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example84.lean#L293-L302

import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_f1.hex_29.Def_Scott1980_Neighborhood_Example84
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ApproximableMap₂
variable {α : Type*} {D : NeighborhoodSystem α}
variable (u : D.Element) (hu : u ≠ D.bot)

theorem Scott1980.Neighborhood.a_of_ne_bot {x : D.Element} (hx : x ≠ D.bot) : (a u).toElementMap x = u := by sorry
