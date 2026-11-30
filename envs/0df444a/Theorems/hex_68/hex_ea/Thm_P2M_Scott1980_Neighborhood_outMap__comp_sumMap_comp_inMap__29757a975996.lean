-- Prove2me | Theorems.hex_68.hex_ea.Thm_P2M_Scott1980_Neighborhood_outMap__comp_sumMap_comp_inMap__29757a975996
-- name    : P2M_Scott1980_Neighborhood_outMap__comp_sumMap_comp_inMap__29757a975996
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:33:37.871916+00:00
-- url     : https://prove2.me/theorems/68ea57d5-9a0b-59d2-b892-aea586e06abd
-- title:
--   P2 M Scott1980 Neighborhood out Map  comp sum Map comp in Map  29757a975996: P2 M Scott1980 Neighborhood out Map  comp sum Map comp in Map  29757a975996
-- statement:
--   **Exercise 3.19(iii) (Scott 1981, PRG-19).** `out₀ ∘ (f + g) ∘ in₀ = f`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise319Sum.lean#L161-L188
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise319Sum.lean#L161-L188

import Definitions.hex_e4.hex_4d.Def_Scott1980_Neighborhood_Exercise318
import Definitions.hex_42.hex_a7.Def_Scott1980_Neighborhood_Exercise319Sum
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β α' β' : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable {V₀' : NeighborhoodSystem α'} {V₁' : NeighborhoodSystem β'}
variable {h₀ : ∀ X, V₀.mem X → X.Nonempty} {h₁ : ∀ Y, V₁.mem Y → Y.Nonempty}
variable {h₀' : ∀ X, V₀'.mem X → X.Nonempty} {h₁' : ∀ Y, V₁'.mem Y → Y.Nonempty}

theorem P2M_Scott1980_Neighborhood_outMap__comp_sumMap_comp_inMap__29757a975996 (f : ApproximableMap V₀ V₀') (g : ApproximableMap V₁ V₁') :
    (outMap₀ (h₀ := h₀') (h₁ := h₁')).comp
      ((sumMap (h₀ := h₀) (h₁ := h₁) (h₀' := h₀') (h₁' := h₁') f g).comp
        (inMap₀ (h₀ := h₀) (h₁ := h₁))) = f := by sorry

alias «Scott1980».«Neighborhood».«outMap₀_comp_sumMap_comp_inMap₀» := P2M_Scott1980_Neighborhood_outMap__comp_sumMap_comp_inMap__29757a975996
