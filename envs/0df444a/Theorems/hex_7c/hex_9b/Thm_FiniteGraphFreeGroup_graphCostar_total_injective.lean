-- Prove2me | Theorems.hex_7c.hex_9b.Thm_FiniteGraphFreeGroup_graphCostar_total_injective
-- name    : FiniteGraphFreeGroup.graphCostar_total_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:08:06.466544+00:00
-- url     : https://prove2.me/theorems/7c9b768a-df45-5be0-ac3d-4820e392b4e9
-- title:
--   Finite Graph Free Group: graph Costar total injective
-- statement:
--   The Finite Graph Free Group construction uses the graph Costar total injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L482-L487
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L482-L487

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

theorem FiniteGraphFreeGroup.graphCostar_total_injective {V : Type u} [Quiver.{u} V]
    {x : V} : Function.Injective (fun s : Quiver.Costar x =>
      (⟨s.1, x, s.2⟩ : Quiver.Total V)) := by sorry
