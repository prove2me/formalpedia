-- Prove2me | Theorems.hex_b6.hex_4b.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_symmRunTag_index
-- name    : MarshallHall.GeneralGrushko.BinaryLabelling.symmRunTag_index
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:14:44.591347+00:00
-- url     : https://prove2.me/theorems/b64b2122-887a-5219-94f4-d2cde29dca11
-- title:
--   Binary Labelling: symm Run Tag index
-- statement:
--   The Binary Labelling construction uses the symm Run Tag index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L383-L385
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L383-L385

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

theorem MarshallHall.GeneralGrushko.BinaryLabelling.symmRunTag_index (r : SymmRunPiece L) :
    binarySumIndex (G := G) (H := H) (L.symmRunTag r) = r.color := by sorry
