-- Prove2me | Theorems.hex_9a.hex_8e.Thm_Scott1980_Neighborhood_Exercise724_notT_lifted_isComputable
-- name    : Scott1980.Neighborhood.Exercise724.notT_lifted_isComputable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:24:40.278137+00:00
-- url     : https://prove2.me/theorems/9a8e7056-fc7b-5a39-98b2-0839756c8222
-- title:
--   Exercise724: not T lifted is Computable
-- statement:
--   **Exercise 7.24, fourth claim, `notT` case.** LUCID's pointwise negation lifts to a computable
--   map of type `(L→T) → (L→T)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L1498-L1499
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L1498-L1499

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_17.hex_06.Def_Scott1980_Neighborhood_Exercise724
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise724
open NeighborhoodSystem Domain.Recursive
open Scott1980.Neighborhood.Example12 (Token zero one)
variable {β γ δ : Type*}

theorem Scott1980.Neighborhood.Exercise724.notT_lifted_isComputable : IsComputableMap LTpres LTpres (postcompose notT) := by sorry
