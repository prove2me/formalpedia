-- Prove2me | Theorems.hex_cf.hex_5d.Thm_FiniteGraphFreeGroup_graphCoverRealizationProjection_vertexStar_preimage
-- name    : FiniteGraphFreeGroup.graphCoverRealizationProjection_vertexStar_preimage
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:06:58.400303+00:00
-- url     : https://prove2.me/theorems/cf5da4be-7307-506f-b128-fce6e7e09e57
-- title:
--   Finite Graph Free Group: graph Cover Realization Projection vertex Star preimage
-- statement:
--   The Finite Graph Free Group construction uses the graph Cover Realization Projection vertex Star preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L400-L445
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L400-L445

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

theorem FiniteGraphFreeGroup.graphCoverRealizationProjection_vertexStar_preimage
    {V : Type u} [Quiver.{u} V] {root v : V} :
    graphCoverRealizationProjection root ⁻¹' graphVertexStar v =
      ⋃ x : graphCoverVertexOver root v, graphVertexStar x.1 := by sorry
