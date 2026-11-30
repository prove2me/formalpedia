-- Prove2me | Theorems.hex_72.hex_7f.Thm_Scott1980_Neighborhood_Exercise619_descMap_le_algHom
-- name    : Scott1980.Neighborhood.Exercise619.descMap_le_algHom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:33:39.951557+00:00
-- url     : https://prove2.me/theorems/727f19d2-fc61-5f26-a51d-ab0b30fa3e3c
-- title:
--   Exercise619: desc Map le alg Hom
-- statement:
--   The Exercise619 construction uses the desc Map le alg Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise623.lean#L511-L514
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise623.lean#L511-L514

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_dd.hex_4c.Def_Scott1980_Neighborhood_Exercise623
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619
variable {N : ScottSys} (hN : ([] : Str) ∈ N.sys.master) (B : TAlgebra (TexpF N))

theorem Scott1980.Neighborhood.Exercise619.descMap_le_algHom (g : AlgHom (ExpAlg N hN) B) : descMap hN B ≤ g.hom.1 := by sorry
