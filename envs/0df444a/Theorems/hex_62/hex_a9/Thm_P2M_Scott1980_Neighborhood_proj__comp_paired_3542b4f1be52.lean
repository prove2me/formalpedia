-- Prove2me | Theorems.hex_62.hex_a9.Thm_P2M_Scott1980_Neighborhood_proj__comp_paired_3542b4f1be52
-- name    : P2M_Scott1980_Neighborhood_proj__comp_paired_3542b4f1be52
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:10:48.466349+00:00
-- url     : https://prove2.me/theorems/62a96473-577c-569d-a945-b67857f6419b
-- title:
--   P2 M Scott1980 Neighborhood proj  comp paired 3542b4f1be52: P2 M Scott1980 Neighborhood proj  comp paired 3542b4f1be52
-- statement:
--   **Proposition 3.4(i) (Scott 1981, PRG-19).** `p₀ ∘ ⟨f, g⟩ = f`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Product.lean#L423-L427
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Product.lean#L423-L427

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

theorem P2M_Scott1980_Neighborhood_proj__comp_paired_3542b4f1be52 (f : ApproximableMap V₂ V₀) (g : ApproximableMap V₂ V₁) :
    (proj₀ V₀ V₁).comp (paired f g) = f := by sorry

alias «Scott1980».«Neighborhood».«proj₀_comp_paired» := P2M_Scott1980_Neighborhood_proj__comp_paired_3542b4f1be52
