-- Prove2me | Theorems.hex_9a.hex_72.Thm_Auto_page9_bound
-- name    : Auto.page9_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:01:07.481036+00:00
-- url     : https://prove2.me/theorems/9a721868-361d-5660-b536-e324bf6aa273
-- title:
--   Auto: page9 bound
-- statement:
--   **The page 9 bound**: `‖ |∑ f_n|^2 - S^2 ‖_2 ≤ 2 A_N^2 M ‖S‖_4`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2409-L2472
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2409-L2472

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

theorem Auto.page9_bound {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : OrderedSuperorthogonal μ f) :
    nrm2 μ (bigH f)
      ≤ hilbertKernelL1 N * (2 * hilbertKernelL1 N * bestConst μ f * nrmS μ f) := by sorry
