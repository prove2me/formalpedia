-- Prove2me | Theorems.hex_83.hex_17.Thm_Auto_bestConst_phaseChange
-- name    : Auto.bestConst_phaseChange
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:04:25.497547+00:00
-- url     : https://prove2.me/theorems/83179576-23fc-5257-8b60-1b1865b5e504
-- title:
--   Auto: best Const phase Change
-- statement:
--   The Auto construction uses the best Const phase Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2596-L2599
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2596-L2599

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

theorem Auto.bestConst_phaseChange {N : ℕ} (μ : Measure α) (f : Fin N → α → ℂ) (c : Fin N → ℂ)
    (hc : ∀ n, ‖c n‖ = 1) : bestConst μ (phaseChange f c) = bestConst μ f := by sorry
