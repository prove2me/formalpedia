-- Prove2me | Theorems.hex_5e.hex_bb.Thm_Auto_integral_sqFun_sq_mul_re
-- name    : Auto.integral_sqFun_sq_mul_re
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:32:11.184422+00:00
-- url     : https://prove2.me/theorems/5ebb1fce-095a-58b8-82b8-ba60a2700899
-- title:
--   Auto: integral sq Fun sq mul re
-- statement:
--   A scalar passes through the `x`-integral against `S^2`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1577-L1585
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1577-L1585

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

theorem Auto.integral_sqFun_sq_mul_re {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) (w : ℂ) (n n' : Fin N) :
    (∫ x, sqFun f x ^ 2 * (w * (f n x * conj (f n' x))).re ∂μ)
      = (w * bilinC μ f n n').re := by sorry
