-- Prove2me | Theorems.hex_8b.hex_63.Thm_MarshallHall_rightMulEquiv_mk
-- name    : MarshallHall.rightMulEquiv_mk
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T07:54:01.478146+00:00
-- url     : https://prove2.me/theorems/8b6348dc-9279-5d53-ae2e-ff1138fd6c77
-- title:
--   Marshall Hall: right Mul Equiv mk
-- statement:
--   The Marshall Hall construction uses the right Mul Equiv mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/PartialAction.lean#L153-L154
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/PartialAction.lean#L153-L154

import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Algebra.Group.Action.Hom
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Logic.Equiv.Fintype
import Definitions.hex_61.hex_7c.Def_MarshallHall_PartialAction
set_option autoImplicit true
open Function
noncomputable section
open MarshallHall
universe u
variable {G : Type u} [Group G]

theorem MarshallHall.rightMulEquiv_mk (H : Subgroup G) (a x : G) :
    rightMulEquiv H a (Quotient.mk'' x) = Quotient.mk'' (x * a) := by sorry

attribute [defeq] MarshallHall.rightMulEquiv_mk
