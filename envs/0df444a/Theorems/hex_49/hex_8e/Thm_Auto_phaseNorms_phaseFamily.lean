-- Prove2me | Theorems.hex_49.hex_8e.Thm_Auto_phaseNorms_phaseFamily
-- name    : Auto.phaseNorms_phaseFamily
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:59:47.283168+00:00
-- url     : https://prove2.me/theorems/498ea498-a437-5e67-a98b-af4886a36d28
-- title:
--   Auto: phase Norms phase Family
-- statement:
--   The competitor sets defining the best constant coincide for a phase-changed family.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2335-L2352
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2335-L2352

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

theorem Auto.phaseNorms_phaseFamily {N : ℕ} (μ : Measure α) (f : Fin N → α → ℂ) (θ : ℝ) :
    phaseNorms μ (phaseFamily f θ) = phaseNorms μ f := by sorry
