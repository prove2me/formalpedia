-- Prove2me | Theorems.hex_8d.hex_d6.Thm_Auto_estimate_2_8
-- name    : Auto.estimate_2_8
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:48:37.81483+00:00
-- url     : https://prove2.me/theorems/8dd6a7f7-d55a-5aac-978b-1e78849cbed1
-- title:
--   Auto: estimate 2 8
-- statement:
--   **Estimate (2.8) of Lemma 2.2**: `‖V‖_2^2 ≤ 4 A_N^2 M^2 ‖S‖_4^2`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1801-L1858
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1801-L1858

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

theorem Auto.estimate_2_8 {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : OrderedSuperorthogonal μ f) :
    ∫ x, bigV f x ^ 2 ∂μ
      ≤ 4 * (hilbertKernelL1 N ^ 2 * (bestConst μ f ^ 2 * nrmS μ f ^ 2)) := by sorry
