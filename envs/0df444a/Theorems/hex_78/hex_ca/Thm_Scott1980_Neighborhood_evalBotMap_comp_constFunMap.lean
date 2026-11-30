-- Prove2me | Theorems.hex_78.hex_ca.Thm_Scott1980_Neighborhood_evalBotMap_comp_constFunMap
-- name    : Scott1980.Neighborhood.evalBotMap_comp_constFunMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:36:59.140393+00:00
-- url     : https://prove2.me/theorems/78ca8d6b-c046-55c4-8168-39a65105dd4d
-- title:
--   Neighborhood: eval Bot Map comp const Fun Map
-- statement:
--   The Neighborhood construction uses the eval Bot Map comp const Fun Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise820.lean#L170-L172
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise820.lean#L170-L172

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u v
variable {α : Type u} {β : Type v} (A : NeighborhoodSystem α) (B : NeighborhoodSystem β)

theorem Scott1980.Neighborhood.evalBotMap_comp_constFunMap : (evalBotMap A B).comp (constFunMap A B) = idMap B := by sorry
