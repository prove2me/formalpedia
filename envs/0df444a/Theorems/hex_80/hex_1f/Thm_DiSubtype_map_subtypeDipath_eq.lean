-- Prove2me | Theorems.hex_80.hex_1f.Thm_DiSubtype_map_subtypeDipath_eq
-- name    : DiSubtype.map_subtypeDipath_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:31:43.921785+00:00
-- url     : https://prove2.me/theorems/801f0ea4-882c-526f-8e91-aab539236208
-- title:
--   Di Subtype: map subtype Dipath eq
-- statement:
--   The Di Subtype construction uses the map subtype Dipath eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dipath_subtype.lean#L48-L51
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dipath_subtype.lean#L48-L51

import Definitions.hex_3a.hex_20.Def_Lean4_fundamental_category
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
set_option autoImplicit true
open Set
open scoped FundamentalCategory unitInterval
attribute [local instance] Dipath.Dihomotopic.setoid
open DiSubtype
variable {X : dTopCat} {X₀ : Set X}
variable {x y z : X}

theorem DiSubtype.map_subtypeDipath_eq {x y : X} (γ : Dipath x y) (hγ : range γ ⊆ X₀) :
    (dπₘ (dTopCat.DirectedSubtypeHom X₀)).toFunctor.map ⟦SubtypeDipath γ hγ⟧ = ⟦γ⟧ := by sorry
