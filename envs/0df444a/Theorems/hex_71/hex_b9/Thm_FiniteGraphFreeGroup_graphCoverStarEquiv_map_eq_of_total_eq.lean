-- Prove2me | Theorems.hex_71.hex_b9.Thm_FiniteGraphFreeGroup_graphCoverStarEquiv_map_eq_of_total_eq
-- name    : FiniteGraphFreeGroup.graphCoverStarEquiv_map_eq_of_total_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:05:54.177975+00:00
-- url     : https://prove2.me/theorems/71b93ba2-899c-5f6e-b91e-4d134cac4fc7
-- title:
--   Finite Graph Free Group: graph Cover Star Equiv map eq of total eq
-- statement:
--   The Finite Graph Free Group construction uses the graph Cover Star Equiv map eq of total eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L489-L512
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L489-L512

import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_52.hex_e2.Def_FiniteGraphFreeGroup_Cover
import Definitions.hex_2e.hex_e2.Def_FiniteGraphFreeGroup_Realization
import Definitions.hex_19.hex_b8.Def_FiniteGraphFreeGroup_TopologicalCover
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
noncomputable section
universe u
open FiniteGraphFreeGroup

theorem FiniteGraphFreeGroup.graphCoverStarEquiv_map_eq_of_total_eq
    {V : Type u} [Quiver.{u} V] {root : V}
    (x : graphCoverVertex root)
    (e f : Quiver.Total (graphCoverVertex root))
    (he : e.left = x) (hf : f.left = x)
    (htot : (⟨e.left.1, e.right.1, e.hom.1⟩ : Quiver.Total V) =
      ⟨f.left.1, f.right.1, f.hom.1⟩) :
    (graphCoverStarEquiv root x) ⟨e.right, he ▸ e.hom⟩ =
      (graphCoverStarEquiv root x) ⟨f.right, hf ▸ f.hom⟩ := by sorry
