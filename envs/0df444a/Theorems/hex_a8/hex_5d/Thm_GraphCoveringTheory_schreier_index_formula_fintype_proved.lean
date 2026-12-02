-- Prove2me | Theorems.hex_a8.hex_5d.Thm_GraphCoveringTheory_schreier_index_formula_fintype_proved
-- name    : GraphCoveringTheory.schreier_index_formula_fintype_proved
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:04:09.936319+00:00
-- url     : https://prove2.me/theorems/a85d3ac0-e8bd-535a-8e75-263c20825bb5
-- title:
--   Graph Covering Theory: schreier index formula fintype proved
-- statement:
--   The Graph Covering Theory construction uses the schreier index formula fintype proved property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/GraphCoveringTheory/IndexFormula.lean#L343-L348
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/GraphCoveringTheory/IndexFormula.lean#L343-L348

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

theorem GraphCoveringTheory.schreier_index_formula_fintype_proved (α : Type u) [Fintype α]
    [Nonempty α] (H : Subgroup (FreeGroup α)) [H.FiniteIndex] :
    Nonempty (H ≃* FreeGroup (Fin
      (1 + H.index * (Fintype.card α - 1)))) := by sorry
