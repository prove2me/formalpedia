-- Prove2me | Theorems.hex_92.hex_e9.Thm_Scott1980_Neighborhood_evalMap_rel_prodNbhd_iff
-- name    : Scott1980.Neighborhood.evalMap_rel_prodNbhd_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:11:52.003749+00:00
-- url     : https://prove2.me/theorems/92e906f2-1b55-5542-b0fb-a1a462baaf2f
-- title:
--   Neighborhood: eval Map rel prod Nbhd iff
-- statement:
--   **Evaluation against a product neighbourhood.** `(F, X) eval Y ↔ F ⊆ [X, Y]`, for any
--   function-space neighbourhood `F` and basic neighbourhoods `X, Y`: every map in `F` relates `X` to `Y`
--   exactly when `F` is contained in the step set `[X, Y] = {f ∣ f X Y}`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L1575-L1584
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L1575-L1584

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)

theorem Scott1980.Neighborhood.evalMap_rel_prodNbhd_iff {F : Set (ApproximableMap V₀ V₁)} (hF : (funSpace V₀ V₁).mem F)
    {X : Set α} (hX : V₀.mem X) {Y : Set β} (hY : V₁.mem Y) :
    (evalMap V₀ V₁).rel (prodNbhd F X) Y ↔ F ⊆ step X Y := by sorry
