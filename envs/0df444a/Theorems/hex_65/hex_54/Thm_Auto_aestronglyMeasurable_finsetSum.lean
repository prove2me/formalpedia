-- Prove2me | Theorems.hex_65.hex_54.Thm_Auto_aestronglyMeasurable_finsetSum
-- name    : Auto.aestronglyMeasurable_finsetSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:33:12.372113+00:00
-- url     : https://prove2.me/theorems/65549c03-f2ef-50c4-af31-89be996fd7ec
-- title:
--   Auto: aestrongly Measurable finset Sum
-- statement:
--   Measurability of a finite sum of functions.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1729-L1736
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1729-L1736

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

theorem Auto.aestronglyMeasurable_finsetSum {ι : Type*} (s : Finset ι) {μ : Measure α}
    {g : ι → α → ℂ} (hg : ∀ i ∈ s, AEStronglyMeasurable (g i) μ) :
    AEStronglyMeasurable (fun x ↦ ∑ i ∈ s, g i x) μ := by sorry
