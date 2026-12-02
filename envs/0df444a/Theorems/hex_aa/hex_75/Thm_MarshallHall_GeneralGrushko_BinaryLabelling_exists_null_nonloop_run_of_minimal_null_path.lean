-- Prove2me | Theorems.hex_aa.hex_75.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_exists_null_nonloop_run_of_minimal_null_path
-- name    : MarshallHall.GeneralGrushko.BinaryLabelling.exists_null_nonloop_run_of_minimal_null_path
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:16:23.29934+00:00
-- url     : https://prove2.me/theorems/aa75e014-2bb3-57a1-bce1-d341b3260c67
-- title:
--   Binary Labelling: exists null nonloop run of minimal null path
-- statement:
--   The Binary Labelling construction uses the exists null nonloop run of minimal null path property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L603-L631
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L603-L631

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

theorem MarshallHall.GeneralGrushko.BinaryLabelling.exists_null_nonloop_run_of_minimal_null_path
    {a b : Symmetrify V}
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V _) a b)
    (hp : p.length ≠ 0)
    (hread : L.symmPathRead p = 1)
    (hminimal : ∀ q : @Quiver.Path (Symmetrify V)
        (@Quiver.symmetrifyQuiver V _) a b,
        L.symmPathRead q = 1 → ¬ q.length < p.length) :
    ∃ r ∈ (symmRunDecomposition (L := L) p).chain.pieces,
      L.symmPathRead r.path = 1 ∧ r.source ≠ r.target := by sorry
