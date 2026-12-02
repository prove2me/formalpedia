-- Prove2me | Theorems.hex_6f.hex_75.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_exists_null_monochromatic_run_of_null_path
-- name    : MarshallHall.GeneralGrushko.BinaryLabelling.exists_null_monochromatic_run_of_null_path
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:16:15.647454+00:00
-- url     : https://prove2.me/theorems/6f759154-725e-4948-ad91-9d3060e55b26
-- title:
--   Binary Labelling: exists null monochromatic run of null path
-- statement:
--   The Binary Labelling construction uses the exists null monochromatic run of null path property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L562-L579
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L562-L579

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

theorem MarshallHall.GeneralGrushko.BinaryLabelling.exists_null_monochromatic_run_of_null_path
    {a b : Symmetrify V}
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V _) a b)
    (hp : p.length ≠ 0)
    (hread : L.symmPathRead p = 1) :
    ∃ r ∈ (symmRunDecomposition (L := L) p).chain.pieces,
      L.symmPathRead r.path = 1 := by sorry
