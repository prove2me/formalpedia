-- Prove2me | Theorems.hex_5b.hex_c2.Thm_MarshallHall_GeneralGrushko_unfoldNew_ne_sourceAt_color
-- name    : MarshallHall.GeneralGrushko.unfoldNew_ne_sourceAt_color
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:28:05.80225+00:00
-- url     : https://prove2.me/theorems/5bc263cb-b6d2-5842-b138-1c285a9a0339
-- title:
--   General Grushko: unfold New ne source At color
-- statement:
--   The General Grushko construction uses the unfold New ne source At color property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L1800-L1813
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L1800-L1813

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

theorem MarshallHall.GeneralGrushko.unfoldNew_ne_sourceAt_color
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) :
    unfoldNew (allArrowSource e₀) ≠
      unfoldVertexAt L (allArrowSource e₀) e₀
        (allArrowSource e₀) (unfoldEdgeColor L e₀) := by sorry
