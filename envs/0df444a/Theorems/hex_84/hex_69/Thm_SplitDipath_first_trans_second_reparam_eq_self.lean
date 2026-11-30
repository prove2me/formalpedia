-- Prove2me | Theorems.hex_84.hex_69.Thm_SplitDipath_first_trans_second_reparam_eq_self
-- name    : SplitDipath.first_trans_second_reparam_eq_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:24:14.04241+00:00
-- url     : https://prove2.me/theorems/84699790-fadc-5119-bbf2-9bfd11173e53
-- title:
--   Split Dipath: first trans second reparam eq self
-- statement:
--   The Split Dipath construction uses the first trans second reparam eq self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_dipath.lean#L89-L93
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_dipath.lean#L89-L93

import Definitions.hex_f8.hex_7b.Def_Lean4_SplitPath_split_path
import Definitions.hex_43.hex_b8.Def_Lean4_SplitPath_split_dipath
import Theorems.hex_5e.hex_15.Thm_SplitPath_first_trans_second_reparam_eq_self

set_option autoImplicit true
noncomputable section
universe u
variable {X : Type u} [DirectedSpace X] {x₀ x₁ : X}
open SplitDipath
open SplitPath
open scoped unitInterval

theorem SplitDipath.first_trans_second_reparam_eq_self (γ : Dipath x₀ x₁) {T: I} (hT₀ : 0 < T) (hT₁ : T < 1) :
  γ = ((FirstPart γ T).trans (SecondPart γ T)).reparam
    (trans_reparam_map hT₀ hT₁) (trans_reparam_map_zero _ _) (trans_reparam_map_one _ _) := by sorry
