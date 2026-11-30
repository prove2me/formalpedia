-- Prove2me | Theorems.hex_b5.hex_8c.Thm_Scott1980_Neighborhood_Exercise823_toApproxMap_bot_eq_constMap
-- name    : Scott1980.Neighborhood.Exercise823.toApproxMap_bot_eq_constMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:53:40.318303+00:00
-- url     : https://prove2.me/theorems/b58ca8d6-b853-5449-985a-8d39a1b640cd
-- title:
--   Exercise823: to Approx Map bot eq const Map
-- statement:
--   **`toApproxMap` of the function space's own bottom element is the constant-bottom map.**
--   Mirrors `Theorem616.lean`'s `botStrict_rel` for the (non-strict) function space `funSpace E E`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise823.lean#L122-L132
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise823.lean#L122-L132

import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_51.hex_9e.Def_Scott1980_Neighborhood_Exercise816
import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6
open Scott1980.Neighborhood.Exercise823
variable {α : Type} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.Exercise823.toApproxMap_bot_eq_constMap (E : NeighborhoodSystem α) :
    toApproxMap (funSpace E E).bot = constMap E E.bot := by sorry
