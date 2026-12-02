-- Prove2me | Theorems.hex_53.hex_00.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_exists_null_piece_of_null_chain
-- name    : MarshallHall.GeneralGrushko.BinaryLabelling.exists_null_piece_of_null_chain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:14:05.775954+00:00
-- url     : https://prove2.me/theorems/5300ce4c-bf56-5fa1-bcfc-e6eba7b5b925
-- title:
--   Binary Labelling: exists null piece of null chain
-- statement:
--   The Binary Labelling construction uses the exists null piece of null chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L472-L504
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L472-L504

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

theorem MarshallHall.GeneralGrushko.BinaryLabelling.exists_null_piece_of_null_chain
    {a b : Symmetrify V} (c : SymmRunChain L a b)
    (hcolors : c.colors.IsChain (fun x y : Bool => x ≠ y))
    (hpieces : c.pieces ≠ [])
    (hread : L.symmPathRead c.path = 1) :
    ∃ r ∈ c.pieces, L.symmPathRead r.path = 1 := by sorry
