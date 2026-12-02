-- Prove2me | Theorems.hex_9c.hex_00.Thm_GraphCoveringTheory_schreier_basis_fintype_proved
-- name    : GraphCoveringTheory.schreier_basis_fintype_proved
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:04:09.117153+00:00
-- url     : https://prove2.me/theorems/9c00118a-6d2f-5093-8956-363870d9aa57
-- title:
--   Graph Covering Theory: schreier basis fintype proved
-- statement:
--   The Graph Covering Theory construction uses the schreier basis fintype proved property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/GraphCoveringTheory/IndexFormula.lean#L321-L341
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/GraphCoveringTheory/IndexFormula.lean#L321-L341

import Definitions.hex_d3.hex_fd.Def_GraphCoveringTheory_SchreierCover
import Mathlib.CategoryTheory.Groupoid.FreeGroupoid
import Mathlib.Tactic
import Definitions.hex_db.hex_51.Def_GraphCoveringTheory_IndexFormula
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.ActionCategory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
universe u
open GraphCoveringTheory

theorem GraphCoveringTheory.schreier_basis_fintype_proved (α : Type u) [Fintype α]
    [Nonempty α] (H : Subgroup (FreeGroup α)) [H.FiniteIndex] :
    Nonempty (FreeGroupBasis
      (Fin (1 + H.index * (Fintype.card α - 1))) H) := by sorry
