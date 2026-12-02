-- Prove2me | Theorems.hex_50.hex_c1.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_symmPathRead_reverse
-- name    : MarshallHall.GeneralGrushko.BinaryLabelling.symmPathRead_reverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:15:35.381167+00:00
-- url     : https://prove2.me/theorems/50c166e1-fc5a-5b69-b132-b6b90507f382
-- title:
--   Binary Labelling: symm Path Read reverse
-- statement:
--   The Binary Labelling construction uses the symm Path Read reverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L189-L199
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L189-L199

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

theorem MarshallHall.GeneralGrushko.BinaryLabelling.symmPathRead_reverse {a b : Symmetrify V}
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V _) a b) :
    L.symmPathRead p.reverse = (L.symmPathRead p)⁻¹ := by sorry
