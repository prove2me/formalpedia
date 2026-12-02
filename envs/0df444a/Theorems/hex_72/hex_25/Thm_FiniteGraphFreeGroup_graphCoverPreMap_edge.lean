-- Prove2me | Theorems.hex_72.hex_25.Thm_FiniteGraphFreeGroup_graphCoverPreMap_edge
-- name    : FiniteGraphFreeGroup.graphCoverPreMap_edge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:05:17.455983+00:00
-- url     : https://prove2.me/theorems/7225b01c-74e7-5814-902e-735980b5d7dc
-- title:
--   Finite Graph Free Group: graph Cover Pre Map edge
-- statement:
--   The Finite Graph Free Group construction uses the graph Cover Pre Map edge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L455-L460
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L455-L460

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

theorem FiniteGraphFreeGroup.graphCoverPreMap_edge {V : Type u} [Quiver.{u} V]
    (root : V) (e : Quiver.Total (graphCoverVertex root)) (t : I) :
    graphRealizationPreMap (graphCoverProjection root)
        (Sum.inr ⟨graphDiscreteEdge e, t⟩) =
      Sum.inr ⟨graphDiscreteEdge
        ⟨e.left.1, e.right.1, e.hom.1⟩, t⟩ := by sorry

attribute [defeq] FiniteGraphFreeGroup.graphCoverPreMap_edge
