-- Prove2me | Theorems.hex_68.hex_25.Thm_P2M_Scott1980_Neighborhood_copair_comp_inMap__38e05f1cb61d
-- name    : P2M_Scott1980_Neighborhood_copair_comp_inMap__38e05f1cb61d
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:37:33.346367+00:00
-- url     : https://prove2.me/theorems/6825648c-cda0-5262-849f-4d5e837a7374
-- title:
--   P2 M Scott1980 Neighborhood copair comp in Map  38e05f1cb61d: P2 M Scott1980 Neighborhood copair comp in Map  38e05f1cb61d
-- statement:
--   **Exercise 3.24(iv) (Scott 1981, PRG-19).** `[a, b] ∘ in₀ = a`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise324Distrib.lean#L105-L118
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise324Distrib.lean#L105-L118

import Definitions.hex_42.hex_a7.Def_Scott1980_Neighborhood_Exercise319Sum
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_f6.hex_fa.Def_Scott1980_Neighborhood_Exercise324Distrib
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
variable {h₀ : ∀ X, V₀.mem X → X.Nonempty} {h₁ : ∀ Y, V₁.mem Y → Y.Nonempty}

theorem P2M_Scott1980_Neighborhood_copair_comp_inMap__38e05f1cb61d (a : ApproximableMap V₀ V₂) (b : ApproximableMap V₁ V₂) :
    (copair (h₀ := h₀) (h₁ := h₁) a b).comp inMap₀ = a := by sorry

alias «Scott1980».«Neighborhood».«copair_comp_inMap₀» := P2M_Scott1980_Neighborhood_copair_comp_inMap__38e05f1cb61d
