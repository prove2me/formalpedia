-- Prove2me | Theorems.hex_ba.hex_8c.Thm_P2M_Scott1980_Neighborhood_outMap__comp_sumMap_comp_inMap__261a6fdd3e6f
-- name    : P2M_Scott1980_Neighborhood_outMap__comp_sumMap_comp_inMap__261a6fdd3e6f
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:34:49.986881+00:00
-- url     : https://prove2.me/theorems/ba8c630c-da84-5f9d-8657-4a5deb9a30bf
-- title:
--   P2 M Scott1980 Neighborhood out Map  comp sum Map comp in Map  261a6fdd3e6f: P2 M Scott1980 Neighborhood out Map  comp sum Map comp in Map  261a6fdd3e6f
-- statement:
--   **Exercise 3.19(iv) (Scott 1981, PRG-19).** `out₁ ∘ (f + g) ∘ in₁ = g`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise319Sum.lean#L191-L215
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise319Sum.lean#L191-L215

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

theorem P2M_Scott1980_Neighborhood_outMap__comp_sumMap_comp_inMap__261a6fdd3e6f (f : ApproximableMap V₀ V₀') (g : ApproximableMap V₁ V₁') :
    (outMap₁ (h₀ := h₀') (h₁ := h₁')).comp
      ((sumMap (h₀ := h₀) (h₁ := h₁) (h₀' := h₀') (h₁' := h₁') f g).comp
        (inMap₁ (h₀ := h₀) (h₁ := h₁))) = g := by sorry

alias «Scott1980».«Neighborhood».«outMap₁_comp_sumMap_comp_inMap₁» := P2M_Scott1980_Neighborhood_outMap__comp_sumMap_comp_inMap__261a6fdd3e6f
