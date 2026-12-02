-- Prove2me | Theorems.hex_d6.hex_fa.Thm_FiniteGraphFreeGroup_graphRealization_vertex_edge_target
-- name    : FiniteGraphFreeGroup.graphRealization_vertex_edge_target
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:07:41.832955+00:00
-- url     : https://prove2.me/theorems/d6fa5b6f-58fd-5293-99fd-976c45558625
-- title:
--   Finite Graph Free Group: graph Realization vertex edge target
-- statement:
--   The Finite Graph Free Group construction uses the graph Realization vertex edge target property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L253-L261
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L253-L261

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

theorem FiniteGraphFreeGroup.graphRealization_vertex_edge_target {V : Type u} [Quiver.{u} V]
    {v : V} {e : Quiver.Total V} {t : I}
    (h : graphRealizationQuotient (Sum.inl (graphDiscreteVertex v)) =
      graphRealizationQuotient (Sum.inr ⟨graphDiscreteEdge e, t⟩))
    (ht : t = 1) : v = e.right := by sorry
