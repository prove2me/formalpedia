-- Prove2me | Theorems.hex_8d.hex_a5.Thm_Auto_extraCancellation_phaseChange
-- name    : Auto.extraCancellation_phaseChange
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:12:08.154054+00:00
-- url     : https://prove2.me/theorems/8da55e20-97b7-59cc-b46e-e5d543b72650
-- title:
--   Auto: extra Cancellation phase Change
-- statement:
--   Hypothesis (2.9) is also unchanged by a unimodular phase change.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2853-L2876
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2853-L2876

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

theorem Auto.extraCancellation_phaseChange {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (h29 : ExtraCancellation μ f) (c : Fin N → ℂ) (hc : ∀ n, ‖c n‖ = 1) :
    ExtraCancellation μ (phaseChange f c) := by sorry
