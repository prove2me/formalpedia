-- Prove2me | Theorems.hex_4e.hex_86.Thm_Scott1980_Neighborhood_isRetraction_idMap
-- name    : Scott1980.Neighborhood.isRetraction_idMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:47:57.512136+00:00
-- url     : https://prove2.me/theorems/4e864a91-6a2b-4371-ad9a-5cd07b49666a
-- title:
--   Neighborhood: is Retraction id Map
-- statement:
--   The identity mapping `I_E` is (trivially) a retraction.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition81.lean#L40-L41
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition81.lean#L40-L41

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_74.hex_79.Def_Scott1980_Neighborhood_Definition81
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.isRetraction_idMap : IsRetraction (idMap E) := by sorry
