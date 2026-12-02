-- Prove2me | Theorems.hex_a5.hex_08.Thm_FiniteGraphFreeGroup_graphEdgeInterior_disjoint
-- name    : FiniteGraphFreeGroup.graphEdgeInterior_disjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:07:14.19539+00:00
-- url     : https://prove2.me/theorems/a50837a7-dd15-50a5-a4a1-e6a96e01db76
-- title:
--   Finite Graph Free Group: graph Edge Interior disjoint
-- statement:
--   The Finite Graph Free Group construction uses the graph Edge Interior disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L1295-L1319
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L1295-L1319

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

theorem FiniteGraphFreeGroup.graphEdgeInterior_disjoint {V : Type u} [Quiver.{u} V]
    {e f : Quiver.Total V} (hef : e ≠ f) :
    Disjoint (graphEdgeInterior e) (graphEdgeInterior f) := by sorry
