-- Prove2me | Theorems.hex_72.hex_b0.Thm_MarshallHall_GeneralGrushko_unfoldSymmMonochromaticPath_read
-- name    : MarshallHall.GeneralGrushko.unfoldSymmMonochromaticPath_read
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:23:57.893174+00:00
-- url     : https://prove2.me/theorems/72b0f80f-bedf-5759-8060-f8328a953d3b
-- title:
--   General Grushko: unfold Symm Monochromatic Path read
-- statement:
--   The General Grushko construction uses the unfold Symm Monochromatic Path read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L1063-L1135
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L1063-L1135

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type v} [Group G] [Group H]
  {V : Type u} [Fintype V] [Quiver V] [HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]

theorem MarshallHall.GeneralGrushko.unfoldSymmMonochromaticPath_read
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) (color : Bool)
    {x y : Symmetrify V}
    (p : @Quiver.Path (Symmetrify V)
      (@Quiver.symmetrifyQuiver V _) x y)
    (hp : L.symmIsMonochromatic p color) :
    (@BinaryLabelling.pathRead G H (UnfoldVertex (allArrowSource e₀))
      _ _ (unfoldQuiver L e₀) (unfoldHasReverse L e₀)
      (unfoldLabelling L e₀) _ _
      (unfoldSymmMonochromaticPath L e₀ color p hp)) =
      L.symmPathRead p := by sorry
