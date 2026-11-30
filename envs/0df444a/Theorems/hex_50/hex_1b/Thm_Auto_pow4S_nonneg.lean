-- Prove2me | Theorems.hex_50.hex_1b.Thm_Auto_pow4S_nonneg
-- name    : Auto.pow4S_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:47:08.156194+00:00
-- url     : https://prove2.me/theorems/501b28c7-b446-5139-896a-ef9898889d99
-- title:
--   Auto: pow4 S nonneg
-- statement:
--   The Auto construction uses the pow4 S nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1243-L1244
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1243-L1244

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
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two

theorem Auto.pow4S_nonneg {N : ℕ} (μ : Measure α) (f : Fin N → α → ℂ) : 0 ≤ pow4S μ f := by sorry
