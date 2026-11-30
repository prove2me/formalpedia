-- Prove2me | Theorems.hex_68.hex_e5.Thm_Scott1980_Neighborhood_funToPair_comp_pairToFun
-- name    : Scott1980.Neighborhood.funToPair_comp_pairToFun
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:51:10.823889+00:00
-- url     : https://prove2.me/theorems/68e5a657-d3c2-5cc4-be45-fc64b42929d7
-- title:
--   Neighborhood: fun To Pair comp pair To Fun
-- statement:
--   **`funToPair ∘ pairToFun = I`.** `(x, y) ↦ (λt. cond(t,x,y)) ↦ (cond(true,x,y),
--   cond(false,x,y)) = (x, y)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L323-L329
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L323-L329

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_2c.hex_60.Def_Scott1980_Neighborhood_Exercise326Sum
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_93.hex_b7.Def_Scott1980_Neighborhood_Exercise819
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
universe u
variable {α : Type u} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.funToPair_comp_pairToFun : (funToPair (E := E)).comp pairToFun = idMap (prod E E) := by sorry
