-- Prove2me | Theorems.hex_be.hex_e0.Thm_DiSubtype_subtype_refl
-- name    : DiSubtype.subtype_refl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:31:39.925653+00:00
-- url     : https://prove2.me/theorems/bee04a3c-cbcb-515f-84d9-c255d0dd6169
-- title:
--   Di Subtype: subtype refl
-- statement:
--   The Di Subtype construction uses the subtype refl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dipath_subtype.lean#L63-L63
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dipath_subtype.lean#L63-L63

import Definitions.hex_3a.hex_20.Def_Lean4_fundamental_category
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
set_option autoImplicit true
open Set
open scoped FundamentalCategory unitInterval
attribute [local instance] Dipath.Dihomotopic.setoid
open DiSubtype
variable {X : dTopCat} {X₀ : Set X}
variable {x y z : X}

theorem DiSubtype.subtype_refl {x : X} (hx : x ∈ X₀) : (SubtypeDipath (Dipath.refl x) (range_refl_subset_of_mem hx)) = Dipath.refl (⟨x, hx⟩ : X₀) := by sorry
