-- Prove2me | Theorems.hex_58.hex_15.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_SymmRunChain_pathRead_eq_factorWordProd_tags
-- name    : MarshallHall.GeneralGrushko.BinaryLabelling.SymmRunChain.pathRead_eq_factorWordProd_tags
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:14:47.766103+00:00
-- url     : https://prove2.me/theorems/58156b94-ce23-585e-942a-7593af1d2b7f
-- title:
--   Symm Run Chain: path Read eq factor Word Prod tags
-- statement:
--   The Symm Run Chain construction uses the path Read eq factor Word Prod tags property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L400-L410
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L400-L410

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

theorem MarshallHall.GeneralGrushko.BinaryLabelling.SymmRunChain.pathRead_eq_factorWordProd_tags
    {a b : Symmetrify V} (c : SymmRunChain L a b) :
    L.symmPathRead (c.path) =
      factorWordProd (G := G) (H := H)
        (c.pieces.map L.symmRunTag) := by sorry
