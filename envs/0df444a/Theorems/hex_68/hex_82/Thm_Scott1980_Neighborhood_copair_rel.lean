-- Prove2me | Theorems.hex_68.hex_82.Thm_Scott1980_Neighborhood_copair_rel
-- name    : Scott1980.Neighborhood.copair_rel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:48:15.995027+00:00
-- url     : https://prove2.me/theorems/68827e38-c1f6-5675-9f57-b0dcb542e84e
-- title:
--   Neighborhood: copair rel
-- statement:
--   The Neighborhood construction uses the copair rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise324Distrib.lean#L99-L102
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise324Distrib.lean#L99-L102

import Definitions.hex_42.hex_a7.Def_Scott1980_Neighborhood_Exercise319Sum
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_f6.hex_fa.Def_Scott1980_Neighborhood_Exercise324Distrib
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
variable {h₀ : ∀ X, V₀.mem X → X.Nonempty} {h₁ : ∀ Y, V₁.mem Y → Y.Nonempty}

theorem Scott1980.Neighborhood.copair_rel {a : ApproximableMap V₀ V₂} {b : ApproximableMap V₁ V₂}
    {W : Set (Option (α ⊕ β))} {Z : Set γ} :
    (copair (h₀ := h₀) (h₁ := h₁) a b).rel W Z ↔ (sum V₀ V₁ h₀ h₁).mem W ∧ V₂.mem Z ∧
      (Z = V₂.master ∨ (∃ X, W = inj₀ X ∧ a.rel X Z) ∨ (∃ Y, W = inj₁ Y ∧ b.rel Y Z)) := by sorry
