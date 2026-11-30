-- Prove2me | Theorems.hex_ae.hex_96.Thm_Auto_continuous_phaseSum
-- name    : Auto.continuous_phaseSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:43:25.408847+00:00
-- url     : https://prove2.me/theorems/ae96d602-b3cb-4c80-b6a2-b69c15a84f0c
-- title:
--   Auto: continuous phase Sum
-- statement:
--   The Auto construction uses the continuous phase Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1671-L1673
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1671-L1673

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
omit [MeasurableSpace α]

theorem Auto.continuous_phaseSum {N : ℕ} (f : Fin N → α → ℂ) (x : α) :
    Continuous fun θ : ℝ ↦ phaseSum f θ x := by sorry
