-- Prove2me | Theorems.hex_81.hex_d1.Thm_Auto_pairingSum_swapPairs
-- name    : Auto.pairingSum_swapPairs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:12:17.839322+00:00
-- url     : https://prove2.me/theorems/81d11862-42a6-5961-a6a1-3745c11a57a6
-- title:
--   Auto: pairing Sum swap Pairs
-- statement:
--   The Auto construction uses the pairing Sum swap Pairs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L655-L659
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L655-L659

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

theorem Auto.pairingSum_swapPairs {N : ℕ} (f : Fin N → α → ℂ) (i j k l : Fin N) (x : α) :
    pairingSum f i j k l x = pairingSum f k l i j x := by sorry
