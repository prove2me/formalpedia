-- Prove2me | Theorems.hex_5e.hex_15.Thm_SplitPath_first_trans_second_reparam_eq_self
-- name    : SplitPath.first_trans_second_reparam_eq_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:22:32.621344+00:00
-- url     : https://prove2.me/theorems/5e153a55-8f73-5fb3-8f79-b77756478bf6
-- title:
--   Split Path: first trans second reparam eq self
-- statement:
--   The Split Path construction uses the first trans second reparam eq self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_path.lean#L151-L157
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_path.lean#L151-L157

import Definitions.hex_87.hex_84.Def_Lean4_interpolate
import Definitions.hex_5d.hex_ce.Def_Lean4_unit_interval_aux
import Definitions.hex_f8.hex_7b.Def_Lean4_SplitPath_split_path
import Theorems.hex_0a.hex_f6.Thm_DirectedMap_ext

set_option autoImplicit true
open scoped unitInterval
noncomputable section
universe u
variable {X : Type u} [DirectedSpace X] {x₀ x₁ : X}
open SplitPath

theorem SplitPath.first_trans_second_reparam_eq_self (γ : Path x₀ x₁) {T: I} (hT₀ : 0 < T) (hT₁ : T < 1) :
    γ = ((FirstPart γ T).trans (SecondPart γ T)).reparam
    (fun t => ⟨trans_reparam T t, trans_reparam_mem_I t hT₀ hT₁⟩)
    (by continuity)
    (Subtype.ext $ trans_reparam_zero T) (Subtype.ext $ trans_reparam_one hT₁) := by sorry
