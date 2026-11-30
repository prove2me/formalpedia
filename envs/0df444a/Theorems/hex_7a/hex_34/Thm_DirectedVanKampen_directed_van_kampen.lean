-- Prove2me | Theorems.hex_7a.hex_34.Thm_DirectedVanKampen_directed_van_kampen
-- name    : DirectedVanKampen.directed_van_kampen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:57:37.132581+00:00
-- url     : https://prove2.me/theorems/7a34b20f-cfe6-56b5-8365-9365419df965
-- title:
--   Directed Van Kampen: directed van kampen
-- statement:
--   The Van Kampen Theorem: the fundamental category functor dπ induces a pushout in the category of categories.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_van_kampen.lean#L59-L72
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_van_kampen.lean#L59-L72

import Mathlib.CategoryTheory.CommSq
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Definitions.hex_0c.hex_75.Def_Lean4_path_descent_helpers
import Definitions.hex_2e.hex_0f.Def_Lean4_dihomotopy_cover
import Definitions.hex_b9.hex_73.Def_Lean4_pushout_alternative
import Definitions.hex_cc.hex_b6.Def_Lean4_dihomotopy_to_path_dihomotopy
import Definitions.hex_dc.hex_f6.Def_Lean4_morphism_aux
import Definitions.hex_bd.hex_a8.Def_Lean4_directed_van_kampen
set_option autoImplicit true
universe u v
open Set
open scoped unitInterval Classical FundamentalCategory
attribute [local instance] Dipath.Dihomotopic.setoid
noncomputable section
open DirectedVanKampen
open FundamentalCategory DiSubtype CategoryTheory
variable {X : dTopCat.{u}} {X₁ X₂ : Set X}
variable (hX : X₁ ∪ X₂ = Set.univ)
variable (X₁_open : IsOpen X₁) (X₂_open : IsOpen X₂)
local notation "i₁" => dTopCat.DirectedSubsetHom $ Set.inter_subset_left
local notation "i₂" => dTopCat.DirectedSubsetHom $ Set.inter_subset_right
local notation "j₁" => dTopCat.DirectedSubtypeHom X₁
local notation "j₂" => dTopCat.DirectedSubtypeHom X₂

theorem DirectedVanKampen.directed_van_kampen (X₁_open : IsOpen X₁) (X₂_open : IsOpen X₂) (hX : X₁ ∪ X₂ = Set.univ) :
    IsPushout (dπₘ i₁) (dπₘ i₂) (dπₘ j₁) (dπₘ j₂) := by sorry
