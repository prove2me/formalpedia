-- Prove2me | Theorems.hex_b8.hex_fc.Thm_Scott1980_Neighborhood_toStrictFilter_toStrictMap
-- name    : Scott1980.Neighborhood.toStrictFilter_toStrictMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:02:03.980294+00:00
-- url     : https://prove2.me/theorems/b8fc4a45-454f-58b0-a7e4-9cd40097a687
-- title:
--   Neighborhood: to Strict Filter to Strict Map
-- statement:
--   `toStrictFilter ∘ toStrictMap = id` (the left inverse of the strict-function-space
--   representation; the mirror of `toStrictMap_toStrictFilter`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem69.lean#L106-L118
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem69.lean#L106-L118

import Definitions.hex_38.hex_aa.Def_Scott1980_Neighborhood_Definition68
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise510
universe u
variable {α β γ : Type*}
  {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.toStrictFilter_toStrictMap (φ : (strictFun V₀ V₁).Element) :
    toStrictFilter (toStrictMap φ) = φ := by sorry
