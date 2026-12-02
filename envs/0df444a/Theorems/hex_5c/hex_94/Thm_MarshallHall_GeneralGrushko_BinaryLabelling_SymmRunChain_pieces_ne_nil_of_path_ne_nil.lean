-- Prove2me | Theorems.hex_5c.hex_94.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_SymmRunChain_pieces_ne_nil_of_path_ne_nil
-- name    : MarshallHall.GeneralGrushko.BinaryLabelling.SymmRunChain.pieces_ne_nil_of_path_ne_nil
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:14:10.782755+00:00
-- url     : https://prove2.me/theorems/5c940a63-7149-51c3-a320-55f6d6b84cc3
-- title:
--   Symm Run Chain: pieces ne nil of path ne nil
-- statement:
--   The Symm Run Chain construction uses the pieces ne nil of path ne nil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L412-L418
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L412-L418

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

theorem MarshallHall.GeneralGrushko.BinaryLabelling.SymmRunChain.pieces_ne_nil_of_path_ne_nil
    {a b : Symmetrify V} (c : SymmRunChain L a b)
    (hpath : c.path.length ≠ 0) :
    c.pieces ≠ [] := by sorry
