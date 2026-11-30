-- Prove2me | Theorems.hex_8a.hex_bc.Thm_P2M_Auto_pairingSum_swap___8ccf8e444902
-- name    : P2M_Auto_pairingSum_swap___8ccf8e444902
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:24:09.012497+00:00
-- url     : https://prove2.me/theorems/8abc3af2-1a10-5495-b65e-291e06cf40fe
-- title:
--   P2 M Auto pairing Sum swap   8ccf8e444902: P2 M Auto pairing Sum swap   8ccf8e444902
-- statement:
--   The P2 M Auto pairing Sum swap   8ccf8e444902 construction uses the P2 M Auto pairing Sum swap   8ccf8e444902 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L643-L647
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L643-L647

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}

theorem P2M_Auto_pairingSum_swap___8ccf8e444902 {N : ℕ} (f : Fin N → α → ℂ) (i j k l : Fin N) (x : α) :
    pairingSum f i j k l x = pairingSum f i j l k x := by sorry

alias «Auto».«pairingSum_swap₃₄» := P2M_Auto_pairingSum_swap___8ccf8e444902
