-- Prove2me | Theorems.hex_85.hex_8e.Thm_P2M_Scott1980_Neighborhood_proj__comp_paired_2f141371fcb4
-- name    : P2M_Scott1980_Neighborhood_proj__comp_paired_2f141371fcb4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:17:24.377222+00:00
-- url     : https://prove2.me/theorems/858e55db-d16c-5cda-bd40-ddc3375d4465
-- title:
--   P2 M Scott1980 Neighborhood proj  comp paired 2f141371fcb4: P2 M Scott1980 Neighborhood proj  comp paired 2f141371fcb4
-- statement:
--   **Proposition 3.4(i) (Scott 1981, PRG-19).** `p₁ ∘ ⟨f, g⟩ = g`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Product.lean#L430-L434
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Product.lean#L430-L434

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ δ : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable {V₂ : NeighborhoodSystem γ}
open ApproximableMap

theorem P2M_Scott1980_Neighborhood_proj__comp_paired_2f141371fcb4 (f : ApproximableMap V₂ V₀) (g : ApproximableMap V₂ V₁) :
    (proj₁ V₀ V₁).comp (paired f g) = g := by sorry

alias «Scott1980».«Neighborhood».«proj₁_comp_paired» := P2M_Scott1980_Neighborhood_proj__comp_paired_2f141371fcb4
