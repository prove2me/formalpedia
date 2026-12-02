-- Prove2me | Theorems.hex_66.hex_7d.Thm_MarshallHall_GeneralGrushko_unfoldSymmMonochromaticPath_edges_original
-- name    : MarshallHall.GeneralGrushko.unfoldSymmMonochromaticPath_edges_original
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:25:04.552858+00:00
-- url     : https://prove2.me/theorems/667d0dcf-54ef-523d-938a-e1afa4df3e3b
-- title:
--   General Grushko: unfold Symm Monochromatic Path edges original
-- statement:
--   The General Grushko construction uses the unfold Symm Monochromatic Path edges original property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L1271-L1347
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L1271-L1347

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

theorem MarshallHall.GeneralGrushko.unfoldSymmMonochromaticPath_edges_original
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) (color : Bool)
    {x y : Symmetrify V}
    (p : @Quiver.Path (Symmetrify V)
      (@Quiver.symmetrifyQuiver V _) x y)
    (hp : L.symmIsMonochromatic p color) :
    ∀ z ∈ unfoldPathEdges L e₀
        (unfoldSymmMonochromaticPath L e₀ color p hp),
      ∃ f : AllArrow (V := V), z = Sum.inl f := by sorry
