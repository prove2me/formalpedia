-- Prove2me | Theorems.hex_4e.hex_77.Thm_Scott1980_Neighborhood_NeighborhoodSystem_principal_injective
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.principal_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:16:38.209916+00:00
-- url     : https://prove2.me/theorems/4e77f8af-e7f3-4dea-b7b1-d3dc37ef7104
-- title:
--   Neighborhood System: principal injective
-- statement:
--   **Factoid 1.7a (Scott 1981, PRG-19) — one-one.** The correspondence `X ↦ ↑X` is injective:
--   `↑X = ↑Y ⟹ X = Y`. Antisymmetry applied to `principal_le_iff` in both directions.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Basic.lean#L377-L381
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Basic.lean#L377-L381

import Mathlib.Data.Set.Basic
import Mathlib.Order.Hom.Basic
import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.principal_injective {X Y : Set α} (hX : V.mem X) (hY : V.mem Y)
    (h : V.principal hX = V.principal hY) : X = Y := by sorry
