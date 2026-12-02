-- Prove2me | Theorems.hex_a5.hex_a3.Thm_FiniteGraphFreeGroup_graphCover_total_eq_of_star_eq
-- name    : FiniteGraphFreeGroup.graphCover_total_eq_of_star_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:06:14.46515+00:00
-- url     : https://prove2.me/theorems/a5a32e81-78db-55e9-a916-5056743d95d6
-- title:
--   Finite Graph Free Group: graph Cover total eq of star eq
-- statement:
--   The Finite Graph Free Group construction uses the graph Cover total eq of star eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L539-L556
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L539-L556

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

theorem FiniteGraphFreeGroup.graphCover_total_eq_of_star_eq
    {V : Type u} [Quiver.{u} V] {root : V}
    (x : graphCoverVertex root)
    (e f : Quiver.Total (graphCoverVertex root))
    (he : e.left = x) (hf : f.left = x)
    (hstar : (⟨e.right, he ▸ e.hom⟩ : Quiver.Star x) =
      ⟨f.right, hf ▸ f.hom⟩) : e = f := by sorry
