-- Prove2me | Theorems.hex_9b.hex_b6.Thm_Auto_nrmS_phaseFamily
-- name    : Auto.nrmS_phaseFamily
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:56:44.922926+00:00
-- url     : https://prove2.me/theorems/9bb66e6f-0d37-5f1b-b889-ec5e7c1b2d02
-- title:
--   Auto: nrm S phase Family
-- statement:
--   The Auto construction uses the nrm S phase Family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2326-L2332
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2326-L2332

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

theorem Auto.nrmS_phaseFamily {N : ℕ} (μ : Measure α) (f : Fin N → α → ℂ) (θ : ℝ) :
    nrmS μ (phaseFamily f θ) = nrmS μ f := by sorry
