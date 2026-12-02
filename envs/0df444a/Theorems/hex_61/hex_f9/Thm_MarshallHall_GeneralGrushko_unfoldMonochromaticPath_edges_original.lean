-- Prove2me | Theorems.hex_61.hex_f9.Thm_MarshallHall_GeneralGrushko_unfoldMonochromaticPath_edges_original
-- name    : MarshallHall.GeneralGrushko.unfoldMonochromaticPath_edges_original
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:25:03.519151+00:00
-- url     : https://prove2.me/theorems/61f91065-c2ef-5e91-a882-e84fd6bbcd13
-- title:
--   General Grushko: unfold Monochromatic Path edges original
-- statement:
--   The General Grushko construction uses the unfold Monochromatic Path edges original property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L1240-L1269
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L1240-L1269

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

theorem MarshallHall.GeneralGrushko.unfoldMonochromaticPath_edges_original
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) (color : Bool)
    {x y : V} (p : @Quiver.Path V _ x y)
    (hp : L.IsMonochromatic p color) :
    ∀ z ∈ unfoldPathEdges L e₀
        (unfoldMonochromaticPath L e₀ color p hp),
      ∃ f : AllArrow (V := V), z = Sum.inl f := by sorry
