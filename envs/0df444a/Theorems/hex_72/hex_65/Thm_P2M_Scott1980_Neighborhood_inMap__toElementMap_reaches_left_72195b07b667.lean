-- Prove2me | Theorems.hex_72.hex_65.Thm_P2M_Scott1980_Neighborhood_inMap__toElementMap_reaches_left_72195b07b667
-- name    : P2M_Scott1980_Neighborhood_inMap__toElementMap_reaches_left_72195b07b667
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:31:52.814145+00:00
-- url     : https://prove2.me/theorems/7265ae8a-f89b-50f4-bba4-044be94c7d9c
-- title:
--   P2 M Scott1980 Neighborhood in Map  to Element Map reaches left 72195b07b667: P2 M Scott1980 Neighborhood in Map  to Element Map reaches left 72195b07b667
-- statement:
--   The image of `in₀` always reaches the left copy (witnessed by `V₀.master`, since `v.master_mem`
--   always holds and `in₀`'s relation only needs `inj₀ X ⊆ inj₀ V₀.master`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L231-L235
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L231-L235

import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}

theorem P2M_Scott1980_Neighborhood_inMap__toElementMap_reaches_left_72195b07b667 {γ δ} {V₀ : NeighborhoodSystem γ} {V₁ : NeighborhoodSystem δ}
    {h₀ : ∀ X, V₀.mem X → X.Nonempty} {h₁ : ∀ Y, V₁.mem Y → Y.Nonempty} (v : V₀.Element) :
    ∃ X, V₀.mem X ∧ ((inMap₀ (h₀ := h₀) (h₁ := h₁)).toElementMap v).mem (inj₀ X) := by sorry

alias «Scott1980».«Neighborhood».«inMap₀_toElementMap_reaches_left» := P2M_Scott1980_Neighborhood_inMap__toElementMap_reaches_left_72195b07b667
