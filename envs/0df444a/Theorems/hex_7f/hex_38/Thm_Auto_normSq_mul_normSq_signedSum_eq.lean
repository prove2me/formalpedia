-- Prove2me | Theorems.hex_7f.hex_38.Thm_Auto_normSq_mul_normSq_signedSum_eq
-- name    : Auto.normSq_mul_normSq_signedSum_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:09:55.247165+00:00
-- url     : https://prove2.me/theorems/7f38453b-65f5-5102-8828-61568a8b9435
-- title:
--   Auto: norm Sq mul norm Sq signed Sum eq
-- statement:
--   The bilinear expansion of `|f_i|^2 |W_i|^2`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2728-L2751
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2728-L2751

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

theorem Auto.normSq_mul_normSq_signedSum_eq {N : ℕ} (f : Fin N → α → ℂ) (i : Fin N) (x : α) :
    ((‖f i x‖ ^ 2 * ‖signedSum f i x‖ ^ 2 : ℝ) : ℂ)
      = ∑ j : Fin N, ∑ k : Fin N,
          ((((j : ℤ) - (i : ℤ)).sign : ℝ) : ℂ) * ((((k : ℤ) - (i : ℤ)).sign : ℝ) : ℂ) *
            ((f i x * conj (f i x)) * (f j x * conj (f k x))) := by sorry
