-- Prove2me | Theorems.hex_6a.hex_10.Thm_Scott1980_Neighborhood_Exercise823_isFinitaryProjection_fixOp
-- name    : Scott1980.Neighborhood.Exercise823.isFinitaryProjection_fixOp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:53:35.317133+00:00
-- url     : https://prove2.me/theorems/6a10888e-c90e-591b-bc55-a7abfe96a6ba
-- title:
--   Exercise823: is Finitary Projection fix Op
-- statement:
--   **Exercise 8.23, Claim 1.** Provided `t` maps finitary projections to finitary projections,
--   `‖t‖ = fix(t)` really is a finitary projection.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise823.lean#L217-L256
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise823.lean#L217-L256

import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_51.hex_9e.Def_Scott1980_Neighborhood_Exercise816
import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6
open Scott1980.Neighborhood.Exercise823
variable {α : Type} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.Exercise823.isFinitaryProjection_fixOp (t : ApproximableMap (funSpace E E) (funSpace E E))
    (ht : ∀ a, IsFinitaryProjection a → IsFinitaryProjection (tOp t a)) :
    IsFinitaryProjection (fixOp t) := by sorry
