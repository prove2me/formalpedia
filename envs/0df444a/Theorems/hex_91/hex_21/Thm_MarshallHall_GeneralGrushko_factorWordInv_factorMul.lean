-- Prove2me | Theorems.hex_91.hex_21.Thm_MarshallHall_GeneralGrushko_factorWordInv_factorMul
-- name    : MarshallHall.GeneralGrushko.factorWordInv_factorMul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:28:20.133846+00:00
-- url     : https://prove2.me/theorems/9121d9ff-225d-5daa-8aa1-782e55b04abe
-- title:
--   General Grushko: factor Word Inv factor Mul
-- statement:
--   The General Grushko construction uses the factor Word Inv factor Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L70-L83
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L70-L83

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_80.hex_42.Def_MarshallHall_GrushkoRemove
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [qV : Quiver V]
  [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]

theorem MarshallHall.GeneralGrushko.factorWordInv_factorMul (x y : Sum G H)
    (hxy : binarySumIndex (G := G) (H := H) x =
      binarySumIndex (G := G) (H := H) y) :
    factorWordInv (factorMul x y) =
      factorMul (factorWordInv y) (factorWordInv x) := by sorry
