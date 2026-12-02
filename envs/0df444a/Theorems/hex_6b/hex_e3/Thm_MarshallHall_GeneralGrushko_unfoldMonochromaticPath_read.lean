-- Prove2me | Theorems.hex_6b.hex_e3.Thm_MarshallHall_GeneralGrushko_unfoldMonochromaticPath_read
-- name    : MarshallHall.GeneralGrushko.unfoldMonochromaticPath_read
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:24:21.766673+00:00
-- url     : https://prove2.me/theorems/6be3cc9e-7ae8-583a-bb19-2ad37ef38de2
-- title:
--   General Grushko: unfold Monochromatic Path read
-- statement:
--   The General Grushko construction uses the unfold Monochromatic Path read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L393-L427
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L393-L427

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

theorem MarshallHall.GeneralGrushko.unfoldMonochromaticPath_read
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) (color : Bool)
    {x y : V} (p : @Quiver.Path V _ x y)
    (hp : L.IsMonochromatic p color) :
    (@BinaryLabelling.pathRead G H (UnfoldVertex (allArrowSource e₀))
      _ _ (unfoldQuiver L e₀) (unfoldHasReverse L e₀)
      (unfoldLabelling L e₀)
      _ _ (unfoldMonochromaticPath L e₀ color p hp)) =
      L.pathRead p := by sorry
