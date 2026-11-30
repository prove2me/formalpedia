-- Prove2me | Theorems.hex_bc.hex_8e.Thm_Scott1980_Neighborhood_toElementMap_projN
-- name    : Scott1980.Neighborhood.toElementMap_projN
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:10:35.934129+00:00
-- url     : https://prove2.me/theorems/bc8ebab1-db1e-5335-91fd-6e96c77e58ba
-- title:
--   Neighborhood: to Element Map proj N
-- statement:
--   `projN n` extracts the `n`-th component: `projN n (z) = component z n`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise316.lean#L327-L339
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise316.lean#L327-L339

import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}
variable (V : NeighborhoodSystem α)
variable {V}
open ApproximableMap

theorem Scott1980.Neighborhood.toElementMap_projN (z : (iterSys V).Element) (n : ℕ) :
    (projN V n).toElementMap z = component z n := by sorry
