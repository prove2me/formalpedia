-- Prove2me | Theorems.hex_bf.hex_c4.Thm_P2M_Scott1980_Neighborhood_outMap__isComputable_3c9d74213cb8
-- name    : P2M_Scott1980_Neighborhood_outMap__isComputable_3c9d74213cb8
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:01:26.70135+00:00
-- url     : https://prove2.me/theorems/bfc4e1b5-bb77-5515-af0d-bbcc15e058ea
-- title:
--   P2 M Scott1980 Neighborhood out Map  is Computable 3c9d74213cb8: P2 M Scott1980 Neighborhood out Map  is Computable 3c9d74213cb8
-- statement:
--   **Theorem 7.4 (Scott 1981, PRG-19) — `out₀` is computable.** `Z_n (out₀) X⁰_m ↔ leftPart Z_n ⊆
--   X⁰_m`; tag-decoded, `leftPart` is `X⁰_{n.2}` on a left copy and `Δ₀` on a right copy/master, so the
--   relation is `incl` against either `n.2` or the master index `k₀` (`X⁰_{k₀} = Δ₀`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem74.lean#L800-L841
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem74.lean#L800-L841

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

theorem P2M_Scott1980_Neighborhood_outMap__isComputable_3c9d74213cb8 (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁) :
    IsComputableMap (sumPresentation P₀ P₁) P₀ (outMap₀ (h₀ := h₀) (h₁ := h₁)) := by sorry

alias «Scott1980».«Neighborhood».«outMap₀_isComputable» := P2M_Scott1980_Neighborhood_outMap__isComputable_3c9d74213cb8
