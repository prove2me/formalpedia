-- Prove2me | Theorems.hex_ba.hex_e0.Thm_Auto_sum_normSq_mul_normSq_signedSum_le
-- name    : Auto.sum_normSq_mul_normSq_signedSum_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:43:19.867149+00:00
-- url     : https://prove2.me/theorems/bae0e22c-5643-5d6c-bdb1-2a6da7213ced
-- title:
--   Auto: sum norm Sq mul norm Sq signed Sum le
-- statement:
--   The bound of (2.6) is dominated by the kernel average.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1693-L1709
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1693-L1709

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

theorem Auto.sum_normSq_mul_normSq_signedSum_le {N : ℕ} (f : Fin N → α → ℂ) (x : α) :
    (∑ m, ‖f m x‖ ^ 2 * ‖signedSum f m x‖ ^ 2)
      ≤ hilbertKernelL1 N * (sqFun f x ^ 2 *
          ∫ θ in (0:ℝ)..1, |hilbertKernel N θ| * ‖phaseSum f θ x‖ ^ 2) := by sorry
