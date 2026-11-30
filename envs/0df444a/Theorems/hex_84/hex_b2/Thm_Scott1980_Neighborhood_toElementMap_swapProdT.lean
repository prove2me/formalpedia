-- Prove2me | Theorems.hex_84.hex_b2.Thm_Scott1980_Neighborhood_toElementMap_swapProdT
-- name    : Scott1980.Neighborhood.toElementMap_swapProdT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:53:33.375103+00:00
-- url     : https://prove2.me/theorems/84b23ee3-9ada-401d-8d2f-6d3572b9ec92
-- title:
--   Neighborhood: to Element Map swap Prod T
-- statement:
--   The Neighborhood construction uses the to Element Map swap Prod T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L291-L294
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L291-L294

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_2c.hex_60.Def_Scott1980_Neighborhood_Exercise326Sum
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_93.hex_b7.Def_Scott1980_Neighborhood_Exercise819
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
universe u
variable {α : Type u} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.toElementMap_swapProdT (x y : E.Element) (t : TD.Element) :
    (swapProdT (E := E)).toElementMap (pair (pair x y) t) = pair t (pair x y) := by sorry
