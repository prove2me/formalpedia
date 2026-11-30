-- Prove2me | Theorems.hex_65.hex_8f.Thm_Scott1980_Neighborhood_isStrict_of_comp_eq_id
-- name    : Scott1980.Neighborhood.isStrict_of_comp_eq_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:21:59.776141+00:00
-- url     : https://prove2.me/theorems/658f79a8-cae1-5f1a-84a0-f48e2c9b87ed
-- title:
--   Neighborhood: is Strict of comp eq id
-- statement:
--   If `a ∘ b = I` then `a` is strict: any (split) iso preserves `⊥`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem69.lean#L74-L81
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem69.lean#L74-L81

import Definitions.hex_38.hex_aa.Def_Scott1980_Neighborhood_Definition68
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise510
universe u
variable {α β γ : Type*}
  {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.isStrict_of_comp_eq_id {a : ApproximableMap V₁ V₀} {b : ApproximableMap V₀ V₁}
    (h : a.comp b = idMap V₀) : IsStrict a := by sorry
