-- Prove2me | Theorems.hex_55.hex_56.Thm_GraphCoveringTheory_schreier_index_formula_fintype
-- name    : GraphCoveringTheory.schreier_index_formula_fintype
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:04:09.834922+00:00
-- url     : https://prove2.me/theorems/5556af6b-10c3-583c-9154-0a4a9df1d745
-- title:
--   Graph Covering Theory: schreier index formula fintype
-- statement:
--   The Graph Covering Theory construction uses the schreier index formula fintype property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/GraphCoveringTheory/IndexFormula.lean#L306-L311
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/GraphCoveringTheory/IndexFormula.lean#L306-L311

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

theorem GraphCoveringTheory.schreier_index_formula_fintype (α : Type u) [Fintype α]
    (H : Subgroup (FreeGroup α)) [H.FiniteIndex] :
    Nonempty (H ≃* FreeGroup (Fin
      (H.index * Fintype.card α + 1 - H.index))) := by sorry
