-- Prove2me | Theorems.hex_61.hex_1c.Thm_Auto_integral_weight_mul_re
-- name    : Auto.integral_weight_mul_re
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:30:32.501633+00:00
-- url     : https://prove2.me/theorems/611c4322-9150-5049-a586-5e9f2dbf992c
-- title:
--   Auto: integral weight mul re
-- statement:
--   Pulling a constant through the weighted kernel integral.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1508-L1519
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1508-L1519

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

theorem Auto.integral_weight_mul_re (N : ℕ) (k : ℤ) (z : ℂ) :
    (∫ θ in (0:ℝ)..1, |hilbertKernel N θ| * (eZ k θ * z).re)
      = (kernelMoment N k * z).re := by sorry
