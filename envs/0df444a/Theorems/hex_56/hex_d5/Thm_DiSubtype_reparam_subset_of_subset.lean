-- Prove2me | Theorems.hex_56.hex_d5.Thm_DiSubtype_reparam_subset_of_subset
-- name    : DiSubtype.reparam_subset_of_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:31:58.621036+00:00
-- url     : https://prove2.me/theorems/56d588d1-f05c-5f2f-8cde-301545130126
-- title:
--   Di Subtype: reparam subset of subset
-- statement:
--   The Di Subtype construction uses the reparam subset of subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dipath_subtype.lean#L88-L91
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dipath_subtype.lean#L88-L91

import Definitions.hex_3a.hex_20.Def_Lean4_fundamental_category
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
set_option autoImplicit true
open Set
open scoped FundamentalCategory unitInterval
attribute [local instance] Dipath.Dihomotopic.setoid
open DiSubtype
variable {X : dTopCat} {X₀ : Set X}
variable {x y z : X}

theorem DiSubtype.reparam_subset_of_subset {γ : Dipath x y} (hγ : range γ ⊆ X₀) {f : D(I, I)} (hf₀ : f 0 = 0) (hf₁ : f 1 = 1) :
    range (γ.reparam f hf₀ hf₁) ⊆ X₀ := by sorry
