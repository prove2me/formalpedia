-- Prove2me | Theorems.hex_b7.hex_14.Thm_MarshallHall_freeGroup_subgroup_separable_proved
-- name    : MarshallHall.freeGroup_subgroup_separable_proved
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T07:55:22.864214+00:00
-- url     : https://prove2.me/theorems/b7142397-4337-59ad-8af0-f738899ccc97
-- title:
--   Marshall Hall: free Group subgroup separable proved
-- statement:
--   The Marshall Hall construction uses the free Group subgroup separable proved property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/Separation.lean#L39-L247
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/Separation.lean#L39-L247

import Definitions.hex_40.hex_58.Def_MarshallHall_FiniteCore
import Mathlib.GroupTheory.Finiteness
import Definitions.hex_75.hex_66.Def_MarshallHall_Separation
set_option autoImplicit true
open Set Function
noncomputable section
open MarshallHall
universe u
variable {α : Type u}

theorem MarshallHall.freeGroup_subgroup_separable_proved
    {α : Type*} [Finite α]
    (H : Subgroup (FreeGroup α))
    [Group.FG H]
    (g : FreeGroup α)
    (hg : g ∉ H) :
    ∃ K : Subgroup (FreeGroup α),
      H ≤ K ∧ K.index ≠ 0 ∧ g ∉ K := by sorry
