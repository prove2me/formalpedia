-- Prove2me | Theorems.hex_bd.hex_b5.Thm_Scott1980_Neighborhood_D_trianglelefteq_funSpace
-- name    : Scott1980.Neighborhood.D_trianglelefteq_funSpace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:37:11.03576+00:00
-- url     : https://prove2.me/theorems/bdb52ad4-bd32-5449-a7e3-c4be31deb45b
-- title:
--   Neighborhood: D trianglelefteq fun Space
-- statement:
--   **Exercise 8.20, `D ⊴ D→D`.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise820.lean#L202-L202
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise820.lean#L202-L202

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u v
variable {α : Type u} (D : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.D_trianglelefteq_funSpace : D ⊴ funSpace D D := by sorry
