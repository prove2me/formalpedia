-- Prove2me | Theorems.hex_b8.hex_4e.Thm_DiSubtype_subtype_reparam
-- name    : DiSubtype.subtype_reparam
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:31:58.588947+00:00
-- url     : https://prove2.me/theorems/b84e6ef3-0e89-5a5a-8312-5c5c7d4f5d4e
-- title:
--   Di Subtype: subtype reparam
-- statement:
--   The Di Subtype construction uses the subtype reparam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dipath_subtype.lean#L83-L86
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dipath_subtype.lean#L83-L86

import Definitions.hex_3a.hex_20.Def_Lean4_fundamental_category
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
import Theorems.hex_3e.hex_0f.Thm_Dipath_range_reparam

set_option autoImplicit true
open Set
open scoped FundamentalCategory unitInterval
attribute [local instance] Dipath.Dihomotopic.setoid
open DiSubtype
variable {X : dTopCat} {X₀ : Set X}
variable {x y z : X}

theorem DiSubtype.subtype_reparam {γ : Dipath x y} (hγ : range γ ⊆ X₀) {f : D(I, I)} (hf₀ : f 0 = 0) (hf₁ : f 1 = 1):
    SubtypeDipath (γ.reparam f hf₀ hf₁) ((Dipath.range_reparam γ f hf₀ hf₁).symm ▸ hγ) =
    (SubtypeDipath γ hγ).reparam f hf₀ hf₁ := by sorry
