-- Prove2me | Theorems.hex_b4.hex_49.Thm_MarshallHall_GeneralGrushko_unfoldNew_ne_old
-- name    : MarshallHall.GeneralGrushko.unfoldNew_ne_old
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:24:00.891545+00:00
-- url     : https://prove2.me/theorems/b449ee73-b1ec-5df5-8495-93ac80377dbf
-- title:
--   General Grushko: unfold New ne old
-- statement:
--   The General Grushko construction uses the unfold New ne old property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L51-L52
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L51-L52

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

theorem MarshallHall.GeneralGrushko.unfoldNew_ne_old (a : V) : unfoldNew a ≠ unfoldOld a := by sorry
