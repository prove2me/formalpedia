-- Prove2me | Theorems.hex_b7.hex_14.Thm_MarshallHall_GeneralGrushko_MarkedBinaryGraph_isGenerating_iff
-- name    : MarshallHall.GeneralGrushko.MarkedBinaryGraph.isGenerating_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:16:46.89763+00:00
-- url     : https://prove2.me/theorems/b714e53d-2cfe-5d64-888e-e27ea3172120
-- title:
--   Marked Binary Graph: is Generating iff
-- statement:
--   The Marked Binary Graph construction uses the is Generating iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L778-L781
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L778-L781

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

theorem MarshallHall.GeneralGrushko.MarkedBinaryGraph.isGenerating_iff :
    M.IsGenerating ↔ Subgroup.closure (Set.range
      (M.labeling.loopRead M.loops)) = ⊤ := by sorry
