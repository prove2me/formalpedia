-- Prove2me | Theorems.hex_66.hex_f5.Thm_Auto_nrm2_le_of_sq_le
-- name    : Auto.nrm2_le_of_sq_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:47:27.217139+00:00
-- url     : https://prove2.me/theorems/66f59f49-c40a-554e-adf5-80b3e45284c3
-- title:
--   Auto: nrm2 le of sq le
-- statement:
--   The Auto construction uses the nrm2 le of sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2380-L2384
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2380-L2384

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

theorem Auto.nrm2_le_of_sq_le {μ : Measure α} {h : α → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hle : (∫ x, h x ^ 2 ∂μ) ≤ C ^ 2) : nrm2 μ h ≤ C := by sorry
