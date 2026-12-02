-- Prove2me | Theorems.hex_a4.hex_d4.Thm_FiniteGraphFreeGroup_graphVertex_injective
-- name    : FiniteGraphFreeGroup.graphVertex_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:01:37.204984+00:00
-- url     : https://prove2.me/theorems/a4d4ccee-d555-5863-8665-051a9fc28b31
-- title:
--   Finite Graph Free Group: graph Vertex injective
-- statement:
--   The Finite Graph Free Group construction uses the graph Vertex injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/Realization.lean#L415-L419
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/Realization.lean#L415-L419

import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order
import Definitions.hex_df.hex_c0.Def_FiniteGraphFreeGroup_Proof
import Definitions.hex_2e.hex_e2.Def_FiniteGraphFreeGroup_Realization
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
noncomputable section
universe u
open FiniteGraphFreeGroup

theorem FiniteGraphFreeGroup.graphVertex_injective {V : Type u} [Quiver.{u} V]
    {v w : V} (h : graphVertex v = graphVertex w) : v = w := by sorry
