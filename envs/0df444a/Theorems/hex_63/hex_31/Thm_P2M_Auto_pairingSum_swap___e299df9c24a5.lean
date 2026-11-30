-- Prove2me | Theorems.hex_63.hex_31.Thm_P2M_Auto_pairingSum_swap___e299df9c24a5
-- name    : P2M_Auto_pairingSum_swap___e299df9c24a5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:11:29.219284+00:00
-- url     : https://prove2.me/theorems/633171c8-54c6-5423-9e8c-840c0d77412f
-- title:
--   P2 M Auto pairing Sum swap   e299df9c24a5: P2 M Auto pairing Sum swap   e299df9c24a5
-- statement:
--   The P2 M Auto pairing Sum swap   e299df9c24a5 construction uses the P2 M Auto pairing Sum swap   e299df9c24a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L637-L641
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L637-L641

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

theorem P2M_Auto_pairingSum_swap___e299df9c24a5 {N : ℕ} (f : Fin N → α → ℂ) (i j k l : Fin N) (x : α) :
    pairingSum f i j k l x = pairingSum f j i k l x := by sorry

alias «Auto».«pairingSum_swap₁₂» := P2M_Auto_pairingSum_swap___e299df9c24a5
