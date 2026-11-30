-- Prove2me | Theorems.hex_d4.hex_89.Thm_Scott1980_Neighborhood_Exercise508_toApproxMap_toFilter
-- name    : Scott1980.Neighborhood.Exercise508.toApproxMap_toFilter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:15:50.486374+00:00
-- url     : https://prove2.me/theorems/d48960f6-c8a3-5505-b5d0-bd85570f7263
-- title:
--   Exercise508: to Approx Map to Filter
-- statement:
--   `toApproxMap ∘ toFilter = id`: the representation of a function-space *element* by an approximable
--   map is a left inverse of `toFilter` (this is `funSpaceEquiv` unfolded).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise508.lean#L67-L70
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise508.lean#L67-L70

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_8a.hex_86.Def_Scott1980_Neighborhood_Exercise508
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise508
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α β γ : Type*}

theorem Scott1980.Neighborhood.Exercise508.toApproxMap_toFilter {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
    (f : ApproximableMap V₀ V₁) : toApproxMap (toFilter f) = f := by sorry
