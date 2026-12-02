-- Prove2me | Theorems.hex_9b.hex_76.Thm_FiniteGraphFreeGroup_graphRealizationMap_forwardPath
-- name    : FiniteGraphFreeGroup.graphRealizationMap_forwardPath
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:01:52.318414+00:00
-- url     : https://prove2.me/theorems/9b764a57-475e-572e-a75f-5f1b22ff9f61
-- title:
--   Finite Graph Free Group: graph Realization Map forward Path
-- statement:
--   The Finite Graph Free Group construction uses the graph Realization Map forward Path property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/Realization.lean#L384-L389
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/Realization.lean#L384-L389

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

theorem FiniteGraphFreeGroup.graphRealizationMap_forwardPath {V W : Type u} [Quiver.{u} V]
    [Quiver.{u} W] (F : V ⥤q W) {a b : V} (e : a ⟶ b) :
    (graphRealizationMap F) ∘ (graphRealizationForwardPath e) =
      graphRealizationForwardPath (F.map e) := by sorry
