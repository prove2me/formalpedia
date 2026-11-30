-- Prove2me | Theorems.hex_6e.hex_29.Thm_Scott1980_Neighborhood_toElementMap_evalBotMap
-- name    : Scott1980.Neighborhood.toElementMap_evalBotMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:32:00.102853+00:00
-- url     : https://prove2.me/theorems/6e29fc38-8cc9-5b2f-b178-151535941866
-- title:
--   Neighborhood: to Element Map eval Bot Map
-- statement:
--   The Neighborhood construction uses the to Element Map eval Bot Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise820.lean#L165-L168
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise820.lean#L165-L168

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u v
variable {α : Type u} {β : Type v} (A : NeighborhoodSystem α) (B : NeighborhoodSystem β)

theorem Scott1980.Neighborhood.toElementMap_evalBotMap (φ : (funSpace A B).Element) :
    (evalBotMap A B).toElementMap φ = (toApproxMap φ).toElementMap A.bot := by sorry
