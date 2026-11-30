-- Prove2me | Theorems.hex_75.hex_1d.Thm_Scott1980_Neighborhood_funSpace_unitSys_isomorphic
-- name    : Scott1980.Neighborhood.funSpace_unitSys_isomorphic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:45:34.51534+00:00
-- url     : https://prove2.me/theorems/751d930a-685b-5fa3-9292-39bd6bdd0037
-- title:
--   Neighborhood: fun Space unit Sys isomorphic
-- statement:
--   **Exercise 8.25 (Scott 1981, PRG-19) — the obstruction `𝟙 → 𝟙 = 𝟙`.** The terminal one-point
--   domain is a fixed point of `→`, carrying no information: this is why "the obvious solution by
--   retracts is of no use".
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825Unit.lean#L73-L74
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825Unit.lean#L73-L74

import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_db.hex_27.Def_Scott1980_Neighborhood_Exercise825Unit
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*}

theorem Scott1980.Neighborhood.funSpace_unitSys_isomorphic : funSpace unitSys unitSys ≅ᴰ unitSys := by sorry
