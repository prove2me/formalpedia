-- Prove2me | Theorems.hex_c2.hex_0c.Thm_FiniteGraphFreeGroup_graphVertexStarPre_isOpen
-- name    : FiniteGraphFreeGroup.graphVertexStarPre_isOpen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:06:16.837265+00:00
-- url     : https://prove2.me/theorems/c20c2354-57a1-5816-a7fc-70dff39c0433
-- title:
--   Finite Graph Free Group: graph Vertex Star Pre is Open
-- statement:
--   The Finite Graph Free Group construction uses the graph Vertex Star Pre is Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L58-L81
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L58-L81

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

theorem FiniteGraphFreeGroup.graphVertexStarPre_isOpen {V : Type u} [Quiver.{u} V]
    (v : V) : IsOpen (graphVertexStarPre v) := by sorry
