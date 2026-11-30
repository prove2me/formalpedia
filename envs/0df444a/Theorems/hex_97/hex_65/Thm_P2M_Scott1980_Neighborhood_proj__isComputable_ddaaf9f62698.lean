-- Prove2me | Theorems.hex_97.hex_65.Thm_P2M_Scott1980_Neighborhood_proj__isComputable_ddaaf9f62698
-- name    : P2M_Scott1980_Neighborhood_proj__isComputable_ddaaf9f62698
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:54:20.181594+00:00
-- url     : https://prove2.me/theorems/976598fc-580a-559c-929e-8f07091e87a9
-- title:
--   P2 M Scott1980 Neighborhood proj  is Computable ddaaf9f62698: P2 M Scott1980 Neighborhood proj  is Computable ddaaf9f62698
-- statement:
--   **Theorem 7.4 (Scott 1981, PRG-19) — `proj₁` is computable.** `(Xₙ⁰ ∪ Xₘ¹) p₁ X¹_k ↔ Xₘ¹ ⊆ X¹_k`
--   (Scott's worked example), a recursive slice of `incl_computable`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem74.lean#L158-L166
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem74.lean#L158-L166

import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_e9.hex_26.Def_Scott1980_Neighborhood_Exercise319
import Definitions.hex_42.hex_a7.Def_Scott1980_Neighborhood_Exercise319Sum
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ α' β' : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem P2M_Scott1980_Neighborhood_proj__isComputable_ddaaf9f62698 (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁) :
    IsComputableMap (prodPresentation P₀ P₁) P₁ (proj₁ V₀ V₁) := by sorry

alias «Scott1980».«Neighborhood».«proj₁_isComputable» := P2M_Scott1980_Neighborhood_proj__isComputable_ddaaf9f62698
