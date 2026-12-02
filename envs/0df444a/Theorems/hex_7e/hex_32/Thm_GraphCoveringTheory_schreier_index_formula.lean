-- Prove2me | Theorems.hex_7e.hex_32.Thm_GraphCoveringTheory_schreier_index_formula
-- name    : GraphCoveringTheory.schreier_index_formula
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:08:56.794028+00:00
-- url     : https://prove2.me/theorems/7e32e563-ac73-52ae-aaf6-927f3c01cde7
-- title:
--   Graph Covering Theory: schreier index formula
-- statement:
--   The Graph Covering Theory construction uses the schreier index formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/Solution.lean#L19-L22
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/Solution.lean#L19-L22

import Definitions.hex_e8.hex_ee.Def_GraphCoveringTheory
import Definitions.hex_d9.hex_99.Def_GraphCoveringTheory_Solution
set_option autoImplicit true
open FreeGroup
noncomputable section
universe u
open GraphCoveringTheory

theorem GraphCoveringTheory.schreier_index_formula (α : Type u) [Fintype α] [Nonempty α]
    (H : Subgroup (FreeGroup α)) [H.FiniteIndex] :
    Nonempty (H ≃* FreeGroup (Fin (1 + H.index * (Fintype.card α - 1)))) := by sorry
