-- Prove2me | Theorems.hex_a7.hex_85.Thm_MarshallHall_GeneralGrushko_MarkedBinaryGraph_exists_null_path
-- name    : MarshallHall.GeneralGrushko.MarkedBinaryGraph.exists_null_path
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:15:02.434649+00:00
-- url     : https://prove2.me/theorems/a785843a-9f85-511b-9835-5ffe806e90db
-- title:
--   Marked Binary Graph: exists null path
-- statement:
--   The Marked Binary Graph construction uses the exists null path property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L817-L833
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L817-L833

import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Mathlib.Combinatorics.Quiver.Cast
import Mathlib.Combinatorics.Quiver.Symmetric
import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} {V : Type v} [Group G] [Group H] [Quiver V]
  [HasInvolutiveReverse V]
open MarshallHall.GeneralGrushko.MarkedBinaryGraph
variable (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)

theorem MarshallHall.GeneralGrushko.MarkedBinaryGraph.exists_null_path (hM : M.IsGenerating) {v : V}
    (hv : Nonempty (@Path (Symmetrify V) _ M.base v)) :
    ∃ p : @Path (Symmetrify V) _ M.base v,
      M.labeling.symmPathRead p = 1 := by sorry
