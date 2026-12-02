-- Prove2me | Theorems.hex_8c.hex_a6.Thm_FiniteGraphFreeGroup_graphEdgePath_mem_graphEdgeInterior
-- name    : FiniteGraphFreeGroup.graphEdgePath_mem_graphEdgeInterior
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:05:27.612152+00:00
-- url     : https://prove2.me/theorems/8ca67beb-03f9-53ed-92f6-c33542b1b278
-- title:
--   Finite Graph Free Group: graph Edge Path mem graph Edge Interior
-- statement:
--   The Finite Graph Free Group construction uses the graph Edge Path mem graph Edge Interior property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L184-L187
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L184-L187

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

theorem FiniteGraphFreeGroup.graphEdgePath_mem_graphEdgeInterior {V : Type u} [Quiver.{u} V]
    (e : Quiver.Total V) {t : I} (ht0 : 0 < t) (ht1 : t < 1) :
    graphEdgePath e t ∈ graphEdgeInterior e := by sorry
