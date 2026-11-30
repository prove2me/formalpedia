-- Prove2me | Theorems.hex_ca.hex_00.Thm_Auto_integral_sqFun_sq_mul_le
-- name    : Auto.integral_sqFun_sq_mul_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:37:05.546856+00:00
-- url     : https://prove2.me/theorems/ca008fa3-eb60-5d30-b6b2-850f98f9413f
-- title:
--   Auto: integral sq Fun sq mul le
-- statement:
--   Hölder: `∫ S^2 |g|^2 ≤ ‖S‖_4^2 ‖g‖_4^2`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1414-L1452
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1414-L1452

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

theorem Auto.integral_sqFun_sq_mul_le {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ} {g : α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) (hg : MemLp g 4 μ) :
    (∫ x, sqFun f x ^ 2 * ‖g x‖ ^ 2 ∂μ) ≤ nrmS μ f ^ 2 * nrm4 μ g ^ 2 := by sorry
