-- Prove2me | Theorems.hex_a7.hex_b6.Thm_Auto_continuous_weight_kernel_pairing
-- name    : Auto.continuous_weight_kernel_pairing
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:16:22.375148+00:00
-- url     : https://prove2.me/theorems/a7b6cea8-e383-5a5b-8ca6-c0108ec93089
-- title:
--   Auto: continuous weight kernel pairing
-- statement:
--   The kernel times the weighted pairing is continuous in `θ`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L3127-L3139
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L3127-L3139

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

theorem Auto.continuous_weight_kernel_pairing {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (W : α → ℂ) (Kf : ℝ → ℂ) (hKf : Continuous Kf)
    (hint : ∀ i j : Fin N, Integrable (fun x ↦ W x * (f i x * conj (f j x))) μ) :
    Continuous fun θ : ℝ ↦
      Kf θ * ∫ x, W x * (Complex.I * ((bigVphase f θ x : ℝ) : ℂ)) ∂μ := by sorry
