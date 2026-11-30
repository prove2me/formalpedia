-- Prove2me | Theorems.hex_c6.hex_c1.Thm_Scott1980_Neighborhood_Exercise112_fin_strictMono
-- name    : Scott1980.Neighborhood.Exercise112.fin_strictMono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:37:38.328983+00:00
-- url     : https://prove2.me/theorems/c6c1a362-b1aa-5a70-a6d3-63eb80a277dd
-- title:
--   Exercise112: fin strict Mono
-- statement:
--   The chain `fin 0 ⊏ fin 1 ⊏ ⋯` is strictly increasing.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise112.lean#L85-L90
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise112.lean#L85-L90

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_c6.hex_fa.Def_Scott1980_Neighborhood_Exercise112
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise112
open Scott1980.Neighborhood NeighborhoodSystem

theorem Scott1980.Neighborhood.Exercise112.fin_strictMono : StrictMono fin := by sorry
