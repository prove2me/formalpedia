-- Prove2me | Theorems.hex_99.hex_e3.Thm_MarshallHall_GeneralGrushko_unfoldVertexAt_of_ne
-- name    : MarshallHall.GeneralGrushko.unfoldVertexAt_of_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:24:06.383416+00:00
-- url     : https://prove2.me/theorems/99e3f701-7eb7-551b-9c8d-1a8aa6ccec2d
-- title:
--   General Grushko: unfold Vertex At of ne
-- statement:
--   The General Grushko construction uses the unfold Vertex At of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L96-L102
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L96-L102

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

theorem MarshallHall.GeneralGrushko.unfoldVertexAt_of_ne
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (x : V) (c : Bool) (hx : x ≠ a) :
    unfoldVertexAt L a e₀ x c = Sum.inl ⟨x, hx⟩ := by sorry
