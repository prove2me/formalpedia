-- Prove2me | Theorems.hex_8c.hex_e8.Thm_Scott1980_Neighborhood_sum_trianglelefteq_prodT
-- name    : Scott1980.Neighborhood.sum_trianglelefteq_prodT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:51:33.820332+00:00
-- url     : https://prove2.me/theorems/8ce882e0-d09a-5e8d-a8c5-838718758259
-- title:
--   Neighborhood: sum trianglelefteq prod T
-- statement:
--   **`E + E ⊴ T × (E × E)`.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L429-L431
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L429-L431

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
variable {α : Type u} {E : NeighborhoodSystem α} (hE : ∀ X, E.mem X → X.Nonempty)

theorem Scott1980.Neighborhood.sum_trianglelefteq_prodT : sum E E hE hE ⊴ prod TD (prod E E) := by sorry
