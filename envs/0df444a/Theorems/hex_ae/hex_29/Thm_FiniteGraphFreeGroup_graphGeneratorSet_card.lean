-- Prove2me | Theorems.hex_ae.hex_29.Thm_FiniteGraphFreeGroup_graphGeneratorSet_card
-- name    : FiniteGraphFreeGroup.graphGeneratorSet_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:00:00.73145+00:00
-- url     : https://prove2.me/theorems/ae298e24-e146-58de-80e1-48cc70f294d4
-- title:
--   Finite Graph Free Group: graph Generator Set card
-- statement:
--   The Finite Graph Free Group construction uses the graph Generator Set card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/Proof.lean#L380-L420
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/Proof.lean#L380-L420

import Mathlib.CategoryTheory.Groupoid.FreeGroupoid
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Definitions.hex_df.hex_c0.Def_FiniteGraphFreeGroup_Proof
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
universe u
open FiniteGraphFreeGroup
variable {V : Type u} [Quiver.{u} V]

theorem FiniteGraphFreeGroup.graphGeneratorSet_card {V : Type u} [Quiver.{u} V]
    [Fintype V] [FiniteQuiver V] [WeaklyConnected V] (root : V) :
    Fintype.card (graphGeneratorSet root) =
      edgeCount (V := V) + 1 - vertexCount (V := V) := by sorry
