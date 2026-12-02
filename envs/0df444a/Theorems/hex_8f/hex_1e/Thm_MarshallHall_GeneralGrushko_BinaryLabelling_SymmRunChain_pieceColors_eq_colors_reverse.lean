-- Prove2me | Theorems.hex_8f.hex_1e.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_SymmRunChain_pieceColors_eq_colors_reverse
-- name    : MarshallHall.GeneralGrushko.BinaryLabelling.SymmRunChain.pieceColors_eq_colors_reverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:14:41.238282+00:00
-- url     : https://prove2.me/theorems/8f1eb1ae-0e21-5620-a2b4-bd4bd344cdfc
-- title:
--   Symm Run Chain: piece Colors eq colors reverse
-- statement:
--   The Symm Run Chain construction uses the piece Colors eq colors reverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L358-L364
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L358-L364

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
open MarshallHall.GeneralGrushko.BinaryLabelling
variable (L : BinaryLabelling (G := G) (H := H) (V := V))

theorem MarshallHall.GeneralGrushko.BinaryLabelling.SymmRunChain.pieceColors_eq_colors_reverse
    {a b : Symmetrify V} (c : SymmRunChain L a b) :
    (c.pieces.map (fun r => r.color)) = c.colors.reverse := by sorry
