-- Prove2me | Theorems.hex_52.hex_69.Thm_P2M_Scott1980_Neighborhood_inMap__isComputable_09fe008869a8
-- name    : P2M_Scott1980_Neighborhood_inMap__isComputable_09fe008869a8
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:01:13.396216+00:00
-- url     : https://prove2.me/theorems/5269debe-3d03-5478-ac75-33549f1515a2
-- title:
--   P2 M Scott1980 Neighborhood in Map  is Computable 09fe008869a8: P2 M Scott1980 Neighborhood in Map  is Computable 09fe008869a8
-- statement:
--   **Theorem 7.4 (Scott 1981, PRG-19) — `in₁` is computable.** Symmetric to `in₀`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem74.lean#L764-L795
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem74.lean#L764-L795

import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_e9.hex_26.Def_Scott1980_Neighborhood_Exercise319
import Definitions.hex_42.hex_a7.Def_Scott1980_Neighborhood_Exercise319Sum
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ α' β' : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable {h₀ : ∀ X, V₀.mem X → X.Nonempty} {h₁ : ∀ Y, V₁.mem Y → Y.Nonempty}
variable {P₀ : ComputablePresentation V₀} {P₁ : ComputablePresentation V₁}
include h₀ h₁

theorem P2M_Scott1980_Neighborhood_inMap__isComputable_09fe008869a8 (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁) :
    IsComputableMap P₁ (sumPresentation P₀ P₁) (inMap₁ (h₀ := h₀) (h₁ := h₁)) := by sorry

alias «Scott1980».«Neighborhood».«inMap₁_isComputable» := P2M_Scott1980_Neighborhood_inMap__isComputable_09fe008869a8
