-- Prove2me | Theorems.hex_b2.hex_9f.Thm_MarshallHall_GeneralGrushko_separatedMap_factorMul
-- name    : MarshallHall.GeneralGrushko.separatedMap_factorMul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:26:20.737665+00:00
-- url     : https://prove2.me/theorems/b29f1db2-8cba-54f3-b494-48ca4b2fa8a6
-- title:
--   General Grushko: separated Map factor Mul
-- statement:
--   The General Grushko construction uses the separated Map factor Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L55-L68
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L55-L68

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

theorem MarshallHall.GeneralGrushko.separatedMap_factorMul (x y : Sum G H)
    (hxy : binarySumIndex (G := G) (H := H) x =
      binarySumIndex (G := G) (H := H) y) :
    separatedMap (factorMul x y) =
      separatedMap x * separatedMap y := by sorry
