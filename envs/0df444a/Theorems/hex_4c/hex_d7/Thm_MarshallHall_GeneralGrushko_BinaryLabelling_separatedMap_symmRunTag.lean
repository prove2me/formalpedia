-- Prove2me | Theorems.hex_4c.hex_d7.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_separatedMap_symmRunTag
-- name    : MarshallHall.GeneralGrushko.BinaryLabelling.separatedMap_symmRunTag
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:14:07.952233+00:00
-- url     : https://prove2.me/theorems/4cd7800c-6f33-5131-a897-fd9f275f39fc
-- title:
--   Binary Labelling: separated Map symm Run Tag
-- statement:
--   The Binary Labelling construction uses the separated Map symm Run Tag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L314-L328
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L314-L328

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

theorem MarshallHall.GeneralGrushko.BinaryLabelling.separatedMap_symmRunTag (r : SymmRunPiece L) :
    separatedMap (L.symmRunTag r) = L.symmPathRead r.path := by sorry
