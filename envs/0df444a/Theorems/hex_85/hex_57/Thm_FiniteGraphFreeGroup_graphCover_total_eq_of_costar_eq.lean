-- Prove2me | Theorems.hex_85.hex_57.Thm_FiniteGraphFreeGroup_graphCover_total_eq_of_costar_eq
-- name    : FiniteGraphFreeGroup.graphCover_total_eq_of_costar_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:06:15.495498+00:00
-- url     : https://prove2.me/theorems/8557fb1e-49d3-511c-8b55-fe8ebcf7ed7b
-- title:
--   Finite Graph Free Group: graph Cover total eq of costar eq
-- statement:
--   The Finite Graph Free Group construction uses the graph Cover total eq of costar eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L558-L575
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L558-L575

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

theorem FiniteGraphFreeGroup.graphCover_total_eq_of_costar_eq
    {V : Type u} [Quiver.{u} V] {root : V}
    (x : graphCoverVertex root)
    (e f : Quiver.Total (graphCoverVertex root))
    (he : e.right = x) (hf : f.right = x)
    (hcostar : (⟨e.left, he ▸ e.hom⟩ : Quiver.Costar x) =
      ⟨f.left, hf ▸ f.hom⟩) : e = f := by sorry
