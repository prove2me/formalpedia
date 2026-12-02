-- Prove2me | Theorems.hex_a7.hex_28.Thm_MarshallHall_GeneralGrushko_unfoldNew_ne_vertexAt_of_ne_source
-- name    : MarshallHall.GeneralGrushko.unfoldNew_ne_vertexAt_of_ne_source
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:24:05.935594+00:00
-- url     : https://prove2.me/theorems/a7281da9-cfba-5174-aa38-890e9e5bd6e1
-- title:
--   General Grushko: unfold New ne vertex At of ne source
-- statement:
--   The General Grushko construction uses the unfold New ne vertex At of ne source property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L1815-L1827
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L1815-L1827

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

theorem MarshallHall.GeneralGrushko.unfoldNew_ne_vertexAt_of_ne_source
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) {b : Symmetrify V}
    (hb : (show V from b) ≠ allArrowSource e₀) :
    unfoldNew (allArrowSource e₀) ≠
      unfoldVertexAt L (allArrowSource e₀) e₀
        (show V from b) (unfoldEdgeColor L e₀) := by sorry
