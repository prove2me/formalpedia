-- Prove2me | Theorems.hex_6b.hex_94.Thm_P2M_Auto_pairingSum_swap___19c4c7703b5f
-- name    : P2M_Auto_pairingSum_swap___19c4c7703b5f
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:12:08.662305+00:00
-- url     : https://prove2.me/theorems/6b946f3c-3db8-4272-a17a-27c8b0d57d39
-- title:
--   P2 M Auto pairing Sum swap   19c4c7703b5f: P2 M Auto pairing Sum swap   19c4c7703b5f
-- statement:
--   The P2 M Auto pairing Sum swap   19c4c7703b5f construction uses the P2 M Auto pairing Sum swap   19c4c7703b5f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L649-L653
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L649-L653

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

theorem P2M_Auto_pairingSum_swap___19c4c7703b5f {N : ℕ} (f : Fin N → α → ℂ) (i j k l : Fin N) (x : α) :
    pairingSum f i j k l x = pairingSum f i k j l x := by sorry

alias «Auto».«pairingSum_swap₂₃» := P2M_Auto_pairingSum_swap___19c4c7703b5f
