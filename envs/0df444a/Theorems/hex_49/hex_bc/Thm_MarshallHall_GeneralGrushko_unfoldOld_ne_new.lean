-- Prove2me | Theorems.hex_49.hex_bc.Thm_MarshallHall_GeneralGrushko_unfoldOld_ne_new
-- name    : MarshallHall.GeneralGrushko.unfoldOld_ne_new
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:24:00.271148+00:00
-- url     : https://prove2.me/theorems/49bcba9f-6c1e-5193-86ff-a2030238837d
-- title:
--   General Grushko: unfold Old ne new
-- statement:
--   The General Grushko construction uses the unfold Old ne new property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L47-L49
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L47-L49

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

theorem MarshallHall.GeneralGrushko.unfoldOld_ne_new (a : V) : unfoldOld a ≠ unfoldNew a := by sorry
