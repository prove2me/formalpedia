-- Prove2me | Theorems.hex_5b.hex_bf.Thm_Scott1980_Neighborhood_smashMap_isComputable
-- name    : Scott1980.Neighborhood.smashMap_isComputable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:22:29.040761+00:00
-- url     : https://prove2.me/theorems/5bbf9f7d-a3dc-4e08-83c9-7c96f5c7150b
-- title:
--   Neighborhood: smash Map is Computable
-- statement:
--   **`f ⊗ g` is computable.** Writing each smash code via its *effective* product index
--   (`smashEnum_eq_eff`), the relation `(smashEnum n) (f⊗g) (smashEnum' m)` decodes to: `m` improper
--   (the codomain master absorbs everything), or `m` proper together with `f`'s and `g`'s r.e. relations
--   on the effective coordinate indices. R.e.-ness then follows from `hf`, `hg`, the codomain properness
--   deciders, and closure of r.e. predicates under `∨`/`∧`/primitive-recursive substitution.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise715.lean#L550-L620
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise715.lean#L550-L620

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
  (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
variable {P₀ P₁}
variable (P₀ P₁)
variable {α' β' : Type*} {V₀' : NeighborhoodSystem α'} {V₁' : NeighborhoodSystem β'}

theorem Scott1980.Neighborhood.smashMap_isComputable (P₀' : ComputablePresentation V₀') (P₁' : ComputablePresentation V₁')
    {f : ApproximableMap V₀ V₀'} {g : ApproximableMap V₁ V₁'}
    (hf : IsComputableMapS P₀.toScott P₀'.toScott f)
    (hg : IsComputableMapS P₁.toScott P₁'.toScott g) :
    IsComputableMapS (smashPresentation P₀ P₁) (smashPresentation P₀' P₁') (smashMap f g) := by sorry
