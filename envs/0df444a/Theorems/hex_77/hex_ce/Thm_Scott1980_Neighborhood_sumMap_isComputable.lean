-- Prove2me | Theorems.hex_77.hex_ce.Thm_Scott1980_Neighborhood_sumMap_isComputable
-- name    : Scott1980.Neighborhood.sumMap_isComputable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:02:14.579453+00:00
-- url     : https://prove2.me/theorems/77ce2201-d622-583d-bfd4-cbebedc0c407
-- title:
--   Neighborhood: sum Map is Computable
-- statement:
--   **Theorem 7.4 (Scott 1981, PRG-19) — `f + g` is computable.** Tag-decoding the sum relation,
--   `Zₙ (f+g) W_m` holds iff `W_m` is the codomain master (decidable in `m`'s tag), or both are left
--   copies (tag `0`) with `X⁰_{n.2} f Y⁰_{m.2}`, or both are right copies (tag `1`) with
--   `X¹_{n.2} g Y¹_{m.2}`. The three disjuncts are r.e. (`REPred.or`): each copy case conjoins a decidable
--   tag test with the reindexed r.e. relation of `f`/`g`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem74.lean#L892-L973
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem74.lean#L892-L973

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

theorem Scott1980.Neighborhood.sumMap_isComputable {V₀' : NeighborhoodSystem α'} {V₁' : NeighborhoodSystem β'}
    {h₀' : ∀ X, V₀'.mem X → X.Nonempty} {h₁' : ∀ Y, V₁'.mem Y → Y.Nonempty}
    (Q₀ : ComputablePresentation V₀') (Q₁ : ComputablePresentation V₁')
    {f : ApproximableMap V₀ V₀'} {g : ApproximableMap V₁ V₁'}
    (hf : IsComputableMap P₀ Q₀ f) (hg : IsComputableMap P₁ Q₁ g) :
    IsComputableMap (sumPresentation P₀ P₁ (h₀ := h₀) (h₁ := h₁))
      (sumPresentation Q₀ Q₁ (h₀ := h₀') (h₁ := h₁'))
      (sumMap (h₀ := h₀) (h₁ := h₁) (h₀' := h₀') (h₁' := h₁') f g) := by sorry
