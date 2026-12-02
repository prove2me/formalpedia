-- Prove2me | Theorems.hex_b0.hex_4b.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_exists_shorter_null_path_of_null_loop_run
-- name    : MarshallHall.GeneralGrushko.BinaryLabelling.exists_shorter_null_path_of_null_loop_run
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:14:54.358278+00:00
-- url     : https://prove2.me/theorems/b04b3066-312e-523c-b129-60345ff6bd11
-- title:
--   Binary Labelling: exists shorter null path of null loop run
-- statement:
--   The Binary Labelling construction uses the exists shorter null path of null loop run property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L439-L470
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L439-L470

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

theorem MarshallHall.GeneralGrushko.BinaryLabelling.exists_shorter_null_path_of_null_loop_run
    {a b : Symmetrify V} (c : SymmRunChain L a b)
    {r : SymmRunPiece L} (hr : r ∈ c.pieces)
    (hloop : r.source = r.target)
    (hread_r : L.symmPathRead r.path = 1)
    (hread_c : L.symmPathRead c.path = 1) :
    ∃ p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V _) a b,
      L.symmPathRead p = 1 ∧ p.length < c.path.length := by sorry
