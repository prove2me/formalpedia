-- Prove2me | Theorems.hex_4c.hex_6c.Thm_P2M_Scott1980_Neighborhood_outMap__comp_inMap__09688e66cf76
-- name    : P2M_Scott1980_Neighborhood_outMap__comp_inMap__09688e66cf76
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:19:44.094797+00:00
-- url     : https://prove2.me/theorems/4c6c82e3-62c6-429c-9f8f-d11040a5e9f2
-- title:
--   P2 M Scott1980 Neighborhood out Map  comp in Map  09688e66cf76: P2 M Scott1980 Neighborhood out Map  comp in Map  09688e66cf76
-- statement:
--   **Exercise 3.18 (Scott 1981, PRG-19).** `out₁ ∘ in₁ = I_{𝒟₁}`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise318.lean#L403-L417
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise318.lean#L403-L417

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Insert
import Definitions.hex_e4.hex_4d.Def_Scott1980_Neighborhood_Exercise318
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*}
variable (V₀ : NeighborhoodSystem α) (V₁ : NeighborhoodSystem β)
variable {V₀ V₁}
variable {h₀ : ∀ X, V₀.mem X → X.Nonempty} {h₁ : ∀ Y, V₁.mem Y → Y.Nonempty}

theorem P2M_Scott1980_Neighborhood_outMap__comp_inMap__09688e66cf76 :
    (outMap₁ (V₀ := V₀) (V₁ := V₁) (h₀ := h₀) (h₁ := h₁)).comp inMap₁ = idMap V₁ := by sorry

alias «Scott1980».«Neighborhood».«outMap₁_comp_inMap₁» := P2M_Scott1980_Neighborhood_outMap__comp_inMap__09688e66cf76
