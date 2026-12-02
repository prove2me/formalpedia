-- Prove2me | Theorems.hex_9e.hex_4e.Thm_FiniteGraphFreeGroup_graphCoverRealizationProjection_vertexStar_injective
-- name    : FiniteGraphFreeGroup.graphCoverRealizationProjection_vertexStar_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:07:08.962988+00:00
-- url     : https://prove2.me/theorems/9e4e775e-724e-52b2-899b-58c0419839aa
-- title:
--   Finite Graph Free Group: graph Cover Realization Projection vertex Star injective
-- statement:
--   The Finite Graph Free Group construction uses the graph Cover Realization Projection vertex Star injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L619-L1012
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L619-L1012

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

theorem FiniteGraphFreeGroup.graphCoverRealizationProjection_vertexStar_injective
    {V : Type u} [Quiver.{u} V] {root v : V}
    (x : graphCoverVertexOver root v) :
    Set.InjOn (graphCoverRealizationProjection root)
      (graphVertexStar x.1) := by sorry
