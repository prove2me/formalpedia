-- Prove2me | Theorems.hex_7a.hex_e5.Thm_Auto_integral_weight_normSq_phaseSum
-- name    : Auto.integral_weight_normSq_phaseSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:31:08.795127+00:00
-- url     : https://prove2.me/theorems/7ae5d69a-ad68-55ea-9d16-1c019c9aea5b
-- title:
--   Auto: integral weight norm Sq phase Sum
-- statement:
--   The kernel average of `|P_N(θ)(x)|^2`, expanded bilinearly.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1523-L1550
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1523-L1550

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

theorem Auto.integral_weight_normSq_phaseSum {N : ℕ} (f : Fin N → α → ℂ) (x : α) :
    (∫ θ in (0:ℝ)..1, |hilbertKernel N θ| * ‖phaseSum f θ x‖ ^ 2)
      = ∑ n : Fin N, ∑ n' : Fin N,
          (kernelMoment N ((n : ℤ) - (n' : ℤ)) * (f n x * conj (f n' x))).re := by sorry
