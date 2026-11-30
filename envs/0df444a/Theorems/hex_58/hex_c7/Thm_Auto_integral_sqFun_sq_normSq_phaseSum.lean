-- Prove2me | Theorems.hex_58.hex_c7.Thm_Auto_integral_sqFun_sq_normSq_phaseSum
-- name    : Auto.integral_sqFun_sq_normSq_phaseSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:32:19.685955+00:00
-- url     : https://prove2.me/theorems/58c79803-6aa3-5ad9-8bf4-60bcf16a8f3b
-- title:
--   Auto: integral sq Fun sq norm Sq phase Sum
-- statement:
--   The `x`-integral of `S^2 |P_N(θ)|^2`, expanded bilinearly.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1609-L1625
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1609-L1625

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

theorem Auto.integral_sqFun_sq_normSq_phaseSum {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) (θ : ℝ) :
    (∫ x, sqFun f x ^ 2 * ‖phaseSum f θ x‖ ^ 2 ∂μ)
      = ∑ n : Fin N, ∑ n' : Fin N,
          (eZ ((n : ℤ) - (n' : ℤ)) θ * bilinC μ f n n').re := by sorry
