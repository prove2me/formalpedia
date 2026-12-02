-- Prove2me | Theorems.hex_cb.hex_f8.Thm_MarshallHall_GeneralGrushko_foldAllArrowToAllArrow_injective
-- name    : MarshallHall.GeneralGrushko.foldAllArrowToAllArrow_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:17:46.886584+00:00
-- url     : https://prove2.me/theorems/cbf82bc9-7a77-5e79-a2f8-a28e9202fecd
-- title:
--   General Grushko: fold All Arrow To All Arrow injective
-- statement:
--   The General Grushko construction uses the fold All Arrow To All Arrow injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L365-L397
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L365-L397

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {V : Type u} [Fintype V]
variable {G H : Type v} [Group G] [Group H]
  [qV : Quiver V] [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]

theorem MarshallHall.GeneralGrushko.foldAllArrowToAllArrow_injective {a b : V}
    (e₀ : AllArrow (V := V)) :
    Function.Injective (foldAllArrowToAllArrow (a := a) (b := b) e₀) := by sorry
