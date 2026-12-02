-- Prove2me | Theorems.hex_a5.hex_35.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_symmPathRead_cast
-- name    : MarshallHall.GeneralGrushko.BinaryLabelling.symmPathRead_cast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:14:25.915866+00:00
-- url     : https://prove2.me/theorems/a5354c25-2630-5328-b94b-b2a4e73726fe
-- title:
--   Binary Labelling: symm Path Read cast
-- statement:
--   The Binary Labelling construction uses the symm Path Read cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L132-L136
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L132-L136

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

theorem MarshallHall.GeneralGrushko.BinaryLabelling.symmPathRead_cast {a b a' b' : Symmetrify V}
    (ha : a = a') (hb : b = b')
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V _) a b) :
    L.symmPathRead (p.cast ha hb) = L.symmPathRead p := by sorry
