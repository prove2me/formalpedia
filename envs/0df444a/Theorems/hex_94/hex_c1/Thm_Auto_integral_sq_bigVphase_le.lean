-- Prove2me | Theorems.hex_94.hex_c1.Thm_Auto_integral_sq_bigVphase_le
-- name    : Auto.integral_sq_bigVphase_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:59:48.996226+00:00
-- url     : https://prove2.me/theorems/94c11767-6459-514f-928a-7dbfbdfeeca0
-- title:
--   Auto: integral sq big Vphase le
-- statement:
--   The uniform bound on `‖V(θ)‖_2` from (2.8).
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2360-L2365
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2360-L2365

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

theorem Auto.integral_sq_bigVphase_le {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : OrderedSuperorthogonal μ f) (θ : ℝ) :
    ∫ x, bigVphase f θ x ^ 2 ∂μ
      ≤ 4 * (hilbertKernelL1 N ^ 2 * (bestConst μ f ^ 2 * nrmS μ f ^ 2)) := by sorry
