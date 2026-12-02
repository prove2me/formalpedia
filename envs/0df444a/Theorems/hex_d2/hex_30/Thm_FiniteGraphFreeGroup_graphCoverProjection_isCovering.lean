-- Prove2me | Theorems.hex_d2.hex_30.Thm_FiniteGraphFreeGroup_graphCoverProjection_isCovering
-- name    : FiniteGraphFreeGroup.graphCoverProjection_isCovering
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:00:31.08455+00:00
-- url     : https://prove2.me/theorems/d230585d-bfc7-5f6a-8664-a5e85ab231d6
-- title:
--   Finite Graph Free Group: graph Cover Projection is Covering
-- statement:
--   The path-lifting projection is a covering of quivers.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/Cover.lean#L115-L118
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/Cover.lean#L115-L118

import Mathlib.Combinatorics.Quiver.Covering
import Definitions.hex_df.hex_c0.Def_FiniteGraphFreeGroup_Proof
import Definitions.hex_52.hex_e2.Def_FiniteGraphFreeGroup_Cover
set_option autoImplicit true
open CategoryTheory Quiver
noncomputable section
universe u
open FiniteGraphFreeGroup

theorem FiniteGraphFreeGroup.graphCoverProjection_isCovering {V : Type u} [Quiver.{u} V] (root : V) :
    (graphCoverProjection root).IsCovering := by sorry
