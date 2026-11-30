-- Prove2me | Theorems.hex_9c.hex_69.Thm_Auto_nrm4_pow_four
-- name    : Auto.nrm4_pow_four
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:26:44.004576+00:00
-- url     : https://prove2.me/theorems/9c69960a-046e-48ba-8a56-6845dedc50e6
-- title:
--   Auto: nrm4 pow four
-- statement:
--   The Auto construction uses the nrm4 pow four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1251-L1253
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1251-L1253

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

theorem Auto.nrm4_pow_four (μ : Measure α) (g : α → ℂ) : nrm4 μ g ^ 4 = pow4 μ g := by sorry
