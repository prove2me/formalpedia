-- Prove2me | Theorems.hex_87.hex_2b.Thm_P2M_Scott1980_Neighborhood_Exercise326_inMap__outMap__eq_of_right_8e0db12c8040
-- name    : P2M_Scott1980_Neighborhood_Exercise326_inMap__outMap__eq_of_right_8e0db12c8040
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:28:21.799907+00:00
-- url     : https://prove2.me/theorems/872bb0b3-6894-51e2-bcb1-c6803cc999d2
-- title:
--   P2 M Scott1980 Neighborhood Exercise326 in Map  out Map  eq of right 8e0db12c8040: P2 M Scott1980 Neighborhood Exercise326 in Map  out Map  eq of right 8e0db12c8040
-- statement:
--   On a "right" element, the round-trip `in₁ ∘ out₁` is the identity.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise326Sum.lean#L284-L310
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise326Sum.lean#L284-L310

import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_42.hex_a7.Def_Scott1980_Neighborhood_Exercise319Sum
import Definitions.hex_2c.hex_60.Def_Scott1980_Neighborhood_Exercise326Sum
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise326
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α β : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable {h₀ : ∀ X, V₀.mem X → X.Nonempty} {h₁ : ∀ Y, V₁.mem Y → Y.Nonempty}

theorem P2M_Scott1980_Neighborhood_Exercise326_inMap__outMap__eq_of_right_8e0db12c8040 {x : (sum V₀ V₁ h₀ h₁).Element}
    (hR : ∃ Y, V₁.mem Y ∧ x.mem (inj₁ Y)) :
    (inMap₁ (h₀ := h₀) (h₁ := h₁)).toElementMap ((outMap₁ (h₀ := h₀) (h₁ := h₁)).toElementMap x) = x := by sorry

alias «Scott1980».«Neighborhood».«Exercise326».«inMap₁_outMap₁_eq_of_right» := P2M_Scott1980_Neighborhood_Exercise326_inMap__outMap__eq_of_right_8e0db12c8040
