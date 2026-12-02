-- Prove2me | Theorems.hex_64.hex_18.Thm_MarshallHall_retractBasisElement_inv
-- name    : MarshallHall.retractBasisElement_inv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:08:32.979592+00:00
-- url     : https://prove2.me/theorems/64182e3f-164e-51d5-924a-867bfc6822a3
-- title:
--   Marshall Hall: retract Basis Element inv
-- statement:
--   The Marshall Hall construction uses the retract Basis Element inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/CoreSupport.lean#L104-L109
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/CoreSupport.lean#L104-L109

import Definitions.hex_f1.hex_66.Def_MarshallHall_GraphBasis
import Definitions.hex_e5.hex_22.Def_MarshallHall_FreeFactor
import Definitions.hex_65.hex_00.Def_MarshallHall_CoreSupport
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
open MarshallHall
universe u
variable {G : Type u} [Groupoid.{u} G] [IsFreeGroupoid G]
attribute [local instance] _p2m_inst_isIso_of_symm

theorem MarshallHall.retractBasisElement_inv {X K : Type u} [Group K]
    (B : FreeGroupBasis X K) (Y : Set X) (z : K) :
    retractBasisElement B Y z⁻¹ = (retractBasisElement B Y z)⁻¹ := by sorry
