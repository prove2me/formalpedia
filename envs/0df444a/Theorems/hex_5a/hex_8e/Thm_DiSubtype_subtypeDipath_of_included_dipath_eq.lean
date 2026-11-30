-- Prove2me | Theorems.hex_5a.hex_8e.Thm_DiSubtype_subtypeDipath_of_included_dipath_eq
-- name    : DiSubtype.subtypeDipath_of_included_dipath_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:31:43.939063+00:00
-- url     : https://prove2.me/theorems/5a8ea5a1-ded7-5cd2-ba86-d3d015e8c078
-- title:
--   Di Subtype: subtype Dipath of included dipath eq
-- statement:
--   The Di Subtype construction uses the subtype Dipath of included dipath eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dipath_subtype.lean#L53-L57
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dipath_subtype.lean#L53-L57

import Definitions.hex_3a.hex_20.Def_Lean4_fundamental_category
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
import Theorems.hex_0a.hex_f6.Thm_DirectedMap_ext

set_option autoImplicit true
open Set
open scoped FundamentalCategory unitInterval
attribute [local instance] Dipath.Dihomotopic.setoid
open DiSubtype
variable {X : dTopCat} {X₀ : Set X}
variable {x y z : X}

theorem DiSubtype.subtypeDipath_of_included_dipath_eq {x y : X₀} (γ : Dipath x y) :
    SubtypeDipath (γ.map (DirectedSubtypeInclusion X₀)) (range_dipath_map_inclusion γ) =
    γ.cast (by ext; rw [←subtypeHom_eq_coe x]; rfl) (by ext; rw [←subtypeHom_eq_coe y]; rfl) := by sorry
