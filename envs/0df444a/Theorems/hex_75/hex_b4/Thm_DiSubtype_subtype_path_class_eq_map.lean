-- Prove2me | Theorems.hex_75.hex_b4.Thm_DiSubtype_subtype_path_class_eq_map
-- name    : DiSubtype.subtype_path_class_eq_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:31:39.978321+00:00
-- url     : https://prove2.me/theorems/75b4ee3f-8f14-5b71-b742-87c22022cae6
-- title:
--   Di Subtype: subtype path class eq map
-- statement:
--   The Di Subtype construction uses the subtype path class eq map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dipath_subtype.lean#L26-L28
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dipath_subtype.lean#L26-L28

import Definitions.hex_3a.hex_20.Def_Lean4_fundamental_category
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
set_option autoImplicit true
open Set
open scoped FundamentalCategory unitInterval
attribute [local instance] Dipath.Dihomotopic.setoid
open DiSubtype
variable {X : dTopCat} {X₀ : Set X}

theorem DiSubtype.subtype_path_class_eq_map {x y : X₀} (γ : Dipath x y) :
    (dπₘ (dTopCat.DirectedSubtypeHom X₀)).toFunctor.map ⟦γ⟧ = ⟦(γ.map (DirectedSubtypeInclusion X₀))⟧ := by sorry
