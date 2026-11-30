-- Prove2me | Theorems.hex_94.hex_3c.Thm_DiSubtype_trans_subset_of_subsets
-- name    : DiSubtype.trans_subset_of_subsets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:31:52.342941+00:00
-- url     : https://prove2.me/theorems/943cf2c7-238c-54fc-b9e0-6d8847a39767
-- title:
--   Di Subtype: trans subset of subsets
-- statement:
--   The Di Subtype construction uses the trans subset of subsets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dipath_subtype.lean#L70-L73
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dipath_subtype.lean#L70-L73

import Definitions.hex_3a.hex_20.Def_Lean4_fundamental_category
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
set_option autoImplicit true
open Set
open scoped FundamentalCategory unitInterval
attribute [local instance] Dipath.Dihomotopic.setoid
open DiSubtype
variable {X : dTopCat} {X₀ : Set X}
variable {x y z : X}

theorem DiSubtype.trans_subset_of_subsets  {γ₁ : Dipath x y} {γ₂ : Dipath y z} (hγ₁ : range γ₁ ⊆ X₀) (hγ₂ : range γ₂ ⊆ X₀) :
    range (γ₁.trans γ₂) ⊆ X₀ := by sorry
