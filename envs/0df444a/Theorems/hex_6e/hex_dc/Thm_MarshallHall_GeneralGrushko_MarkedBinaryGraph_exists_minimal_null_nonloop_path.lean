-- Prove2me | Theorems.hex_6e.hex_dc.Thm_MarshallHall_GeneralGrushko_MarkedBinaryGraph_exists_minimal_null_nonloop_path
-- name    : MarshallHall.GeneralGrushko.MarkedBinaryGraph.exists_minimal_null_nonloop_path
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:16:48.981565+00:00
-- url     : https://prove2.me/theorems/6edc1deb-21ca-5ebe-8876-75ea05e0e6f7
-- title:
--   Marked Binary Graph: exists minimal null nonloop path
-- statement:
--   The Marked Binary Graph construction uses the exists minimal null nonloop path property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L855-L881
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L855-L881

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

theorem MarshallHall.GeneralGrushko.MarkedBinaryGraph.exists_minimal_null_nonloop_path [Fintype V]
    (hgen : M.IsGenerating) (hconn : M.WeaklyConnected)
    (hcard : 1 < Fintype.card V) :
    ∃ v : V, v ≠ M.base ∧
      ∃ p : @Path (Symmetrify V) _ M.base v,
        M.labeling.symmPathRead p = 1 ∧
        ∀ q : @Path (Symmetrify V) _ M.base v,
          M.labeling.symmPathRead q = 1 → ¬ q.length < p.length := by sorry
