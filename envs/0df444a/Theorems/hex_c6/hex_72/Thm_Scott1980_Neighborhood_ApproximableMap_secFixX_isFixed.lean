-- Prove2me | Theorems.hex_c6.hex_72.Thm_Scott1980_Neighborhood_ApproximableMap_secFixX_isFixed
-- name    : Scott1980.Neighborhood.ApproximableMap.secFixX_isFixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:27:22.595559+00:00
-- url     : https://prove2.me/theorems/c67226ac-a10e-5ac6-a0f0-7016ee25b42f
-- title:
--   Approximable Map: sec Fix X is Fixed
-- statement:
--   `!x. τ(x, y)` is a fixed point of the section: `τ(!x.τ(x,y), y) = !x.τ(x,y)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition53.lean#L62-L64
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition53.lean#L62-L64

import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_0e.hex_ef.Def_Scott1980_Neighborhood_Proposition53
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.secFixX_isFixed (τ : ApproximableMap (prod V₀ V₁) V₀) (y : V₁.Element) :
    τ.toElementMap (pair ((secFixX τ).toElementMap y) y) = (secFixX τ).toElementMap y := by sorry
