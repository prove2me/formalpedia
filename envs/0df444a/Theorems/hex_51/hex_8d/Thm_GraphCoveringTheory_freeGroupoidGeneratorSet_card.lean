-- Prove2me | Theorems.hex_51.hex_8d.Thm_GraphCoveringTheory_freeGroupoidGeneratorSet_card
-- name    : GraphCoveringTheory.freeGroupoidGeneratorSet_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:04:12.234278+00:00
-- url     : https://prove2.me/theorems/518d23a2-1f57-506c-81b7-fc3c547d0f0b
-- title:
--   Graph Covering Theory: free Groupoid Generator Set card
-- statement:
--   The Graph Covering Theory construction uses the free Groupoid Generator Set card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/GraphCoveringTheory/IndexFormula.lean#L88-L122
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/GraphCoveringTheory/IndexFormula.lean#L88-L122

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

theorem GraphCoveringTheory.freeGroupoidGeneratorSet_card (G : Type u) [Groupoid G]
    [IsFreeGroupoid G] [IsConnected G]
    [Fintype (IsFreeGroupoid.Generators G)]
    [∀ a b : IsFreeGroupoid.Generators G, Fintype (a ⟶ b)] (r : G) :
    Fintype.card (freeGroupoidGeneratorSet G r) =
      Fintype.card (Quiver.Total (IsFreeGroupoid.Generators G)) + 1 -
        Fintype.card (IsFreeGroupoid.Generators G) := by sorry
