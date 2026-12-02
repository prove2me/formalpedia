-- Prove2me | Theorems.hex_5f.hex_2e.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_symmPathRead_mono_false
-- name    : MarshallHall.GeneralGrushko.BinaryLabelling.symmPathRead_mono_false
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:14:36.649854+00:00
-- url     : https://prove2.me/theorems/5f2ebdbd-0947-5d86-82a3-2b7e7a1d477f
-- title:
--   Binary Labelling: symm Path Read mono false
-- statement:
--   The Binary Labelling construction uses the symm Path Read mono false property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L249-L256
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L249-L256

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

theorem MarshallHall.GeneralGrushko.BinaryLabelling.symmPathRead_mono_false {a b : Symmetrify V}
    {p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V _) a b}
    (hp : L.symmIsMonochromatic p false) :
    ∃ g : G, L.symmPathRead p = Monoid.Coprod.inl g := by sorry
