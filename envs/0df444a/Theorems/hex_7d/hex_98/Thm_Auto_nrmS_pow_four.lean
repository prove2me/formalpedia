-- Prove2me | Theorems.hex_7d.hex_98.Thm_Auto_nrmS_pow_four
-- name    : Auto.nrmS_pow_four
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:05:26.210067+00:00
-- url     : https://prove2.me/theorems/7d98bd88-33da-5b4f-b14b-ee832e6c84a6
-- title:
--   Auto: nrm S pow four
-- statement:
--   The Auto construction uses the nrm S pow four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1255-L1257
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1255-L1257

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

theorem Auto.nrmS_pow_four {N : ℕ} (μ : Measure α) (f : Fin N → α → ℂ) : nrmS μ f ^ 4 = pow4S μ f := by sorry
