-- Prove2me | Theorems.hex_af.hex_64.Thm_Scott1980_Neighborhood_prod_trianglelefteq_funSpace_TD
-- name    : Scott1980.Neighborhood.prod_trianglelefteq_funSpace_TD
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:51:24.747817+00:00
-- url     : https://prove2.me/theorems/af64dac8-6852-535e-9ff8-3ed168c7d5b1
-- title:
--   Neighborhood: prod trianglelefteq fun Space TD
-- statement:
--   **`E × E ⊴ (T → E)`.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L348-L350
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L348-L350

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_2c.hex_60.Def_Scott1980_Neighborhood_Exercise326Sum
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_93.hex_b7.Def_Scott1980_Neighborhood_Exercise819
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
universe u
variable {α : Type u} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.prod_trianglelefteq_funSpace_TD : prod E E ⊴ funSpace TD E := by sorry
