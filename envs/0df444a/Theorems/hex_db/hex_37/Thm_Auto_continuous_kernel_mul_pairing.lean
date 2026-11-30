-- Prove2me | Theorems.hex_db.hex_37.Thm_Auto_continuous_kernel_mul_pairing
-- name    : Auto.continuous_kernel_mul_pairing
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:00:01.832764+00:00
-- url     : https://prove2.me/theorems/db37cc47-1a76-512a-8221-f7fc3345216e
-- title:
--   Auto: continuous kernel mul pairing
-- statement:
--   The Auto construction uses the continuous kernel mul pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2392-L2406
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2392-L2406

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

theorem Auto.continuous_kernel_mul_pairing {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) :
    Continuous fun θ : ℝ ↦ hilbertKernel N θ * ∫ x, bigH f x * bigVphase f θ x ∂μ := by sorry
