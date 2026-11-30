-- Prove2me | Theorems.hex_ae.hex_a5.Thm_P2M_Scott1980_Neighborhood_inMap__isComputable_8b60557c345a
-- name    : P2M_Scott1980_Neighborhood_inMap__isComputable_8b60557c345a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:01:12.678416+00:00
-- url     : https://prove2.me/theorems/aea5eaec-0748-5919-9405-87cd2c059a1c
-- title:
--   P2 M Scott1980 Neighborhood in Map  is Computable 8b60557c345a: P2 M Scott1980 Neighborhood in Map  is Computable 8b60557c345a
-- statement:
--   **Theorem 7.4 (Scott 1981, PRG-19) — `in₀` is computable.** `X⁰ₙ (in₀) Z_m ↔ 0X⁰ₙ ⊆ Z_m`, which
--   tag-decodes to `(m = 0X⁰ ∧ X⁰ₙ ⊆ X⁰_{m.2}) ∨ (m = master)` (`m = 1X¹` is impossible as `X⁰ₙ ≠ ∅`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem74.lean#L730-L761
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem74.lean#L730-L761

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

theorem P2M_Scott1980_Neighborhood_inMap__isComputable_8b60557c345a (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁) :
    IsComputableMap P₀ (sumPresentation P₀ P₁) (inMap₀ (h₀ := h₀) (h₁ := h₁)) := by sorry

alias «Scott1980».«Neighborhood».«inMap₀_isComputable» := P2M_Scott1980_Neighborhood_inMap__isComputable_8b60557c345a
