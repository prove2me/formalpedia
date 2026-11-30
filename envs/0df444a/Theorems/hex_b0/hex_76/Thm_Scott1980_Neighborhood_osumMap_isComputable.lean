-- Prove2me | Theorems.hex_b0.hex_76.Thm_Scott1980_Neighborhood_osumMap_isComputable
-- name    : Scott1980.Neighborhood.osumMap_isComputable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:22:20.12522+00:00
-- url     : https://prove2.me/theorems/b07649e6-1b49-5f27-98d7-6570ee276c19
-- title:
--   Neighborhood: osum Map is Computable
-- statement:
--   **`f ⊕ g` is computable.** The relation `(osumEnum n) (f⊕g) (osumEnum' m)` decodes by tags: `m`
--   improper (master absorbs), or `m`/`n` both proper left copies with `f`'s r.e. relation, or both
--   proper right copies with `g`'s.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise715.lean#L1421-L1513
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise715.lean#L1421-L1513

import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
import Definitions.hex_2a.hex_84.Def_Scott1980_Neighborhood_Exercise715
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*}
open Exercise510
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  (h₀ : ∀ X, V₀.mem X → X.Nonempty) (h₁ : ∀ Y, V₁.mem Y → Y.Nonempty)
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
variable {P₀ P₁}
variable {h₀ h₁}
variable (P₀ P₁)
variable {α' β' : Type*} {V₀' : NeighborhoodSystem α'} {V₁' : NeighborhoodSystem β'}
  (h₀' : ∀ X, V₀'.mem X → X.Nonempty) (h₁' : ∀ Y, V₁'.mem Y → Y.Nonempty)

theorem Scott1980.Neighborhood.osumMap_isComputable (P₀' : ComputablePresentation V₀') (P₁' : ComputablePresentation V₁')
    {f : ApproximableMap V₀ V₀'} {g : ApproximableMap V₁ V₁'}
    (hf : IsComputableMapS P₀.toScott P₀'.toScott f)
    (hg : IsComputableMapS P₁.toScott P₁'.toScott g) :
    IsComputableMapS (osumPresentation h₀ h₁ (P₀ := P₀) (P₁ := P₁))
      (osumPresentation h₀' h₁' (P₀ := P₀') (P₁ := P₁')) (osumMap h₀' h₁' f g) := by sorry
