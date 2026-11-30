-- Prove2me | Theorems.hex_75.hex_9f.Thm_Auto_integral_sq_bigV_le
-- name    : Auto.integral_sq_bigV_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:26:45.163027+00:00
-- url     : https://prove2.me/theorems/759ffbe6-5797-4b54-8dd8-2851eceacb94
-- title:
--   Auto: integral sq big V le
-- statement:
--   **Estimate (2.6) of Lemma 2.2.** The cancellation over quadruples leaves only the
--   row sums: `‖V‖_2^2 ≤ 4 ∫ ∑_i R_i^2`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1045-L1072
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1045-L1072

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

theorem Auto.integral_sq_bigV_le {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : OrderedSuperorthogonal μ f) :
    ∫ x, bigV f x ^ 2 ∂μ ≤ 4 * ∫ x, ∑ i, rowSum f i x ^ 2 ∂μ := by sorry
