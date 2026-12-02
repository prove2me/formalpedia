-- Prove2me | Theorems.hex_71.hex_45.Thm_MarshallHall_GeneralGrushko_foldSymmPathAvoid_of_geometricallySimple
-- name    : MarshallHall.GeneralGrushko.foldSymmPathAvoid_of_geometricallySimple
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:18:18.49074+00:00
-- url     : https://prove2.me/theorems/7145429f-085e-50b7-8691-cf038c263ab8
-- title:
--   General Grushko: fold Symm Path Avoid of geometrically Simple
-- statement:
--   The General Grushko construction uses the fold Symm Path Avoid of geometrically Simple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L911-L976
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L911-L976

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {V : Type u} [Fintype V]
variable {G H : Type v} [Group G] [Group H]
  [qV : Quiver V] [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]

theorem MarshallHall.GeneralGrushko.foldSymmPathAvoid_of_geometricallySimple
    {a c b : Symmetrify V}
    (e : @Quiver.Hom (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) a c)
    (q : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) c b)
    (hsimple : GeometricallySimple (qV := qV) (e.toPath.comp q)) :
    foldSymmPathAvoid (symmOrientedArrow e) q := by sorry
