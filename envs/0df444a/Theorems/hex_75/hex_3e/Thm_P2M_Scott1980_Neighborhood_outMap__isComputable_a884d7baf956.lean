-- Prove2me | Theorems.hex_75.hex_3e.Thm_P2M_Scott1980_Neighborhood_outMap__isComputable_a884d7baf956
-- name    : P2M_Scott1980_Neighborhood_outMap__isComputable_a884d7baf956
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:02:02.008188+00:00
-- url     : https://prove2.me/theorems/753ed459-6e89-5732-839f-6232ba599cf0
-- title:
--   P2 M Scott1980 Neighborhood out Map  is Computable a884d7baf956: P2 M Scott1980 Neighborhood out Map  is Computable a884d7baf956
-- statement:
--   **Theorem 7.4 (Scott 1981, PRG-19) — `out₁` is computable.** Symmetric to `out₀` via `rightPart`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem74.lean#L844-L885
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem74.lean#L844-L885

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

theorem P2M_Scott1980_Neighborhood_outMap__isComputable_a884d7baf956 (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁) :
    IsComputableMap (sumPresentation P₀ P₁) P₁ (outMap₁ (h₀ := h₀) (h₁ := h₁)) := by sorry

alias «Scott1980».«Neighborhood».«outMap₁_isComputable» := P2M_Scott1980_Neighborhood_outMap__isComputable_a884d7baf956
