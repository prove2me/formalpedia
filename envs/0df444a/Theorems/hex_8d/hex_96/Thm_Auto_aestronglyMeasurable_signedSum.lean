-- Prove2me | Theorems.hex_8d.hex_96.Thm_Auto_aestronglyMeasurable_signedSum
-- name    : Auto.aestronglyMeasurable_signedSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:47:28.19932+00:00
-- url     : https://prove2.me/theorems/8d96176e-4d41-52d9-b01c-2dc8c0ec44c0
-- title:
--   Auto: aestrongly Measurable signed Sum
-- statement:
--   The Auto construction uses the aestrongly Measurable signed Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1738-L1743
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1738-L1743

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

theorem Auto.aestronglyMeasurable_signedSum {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) (m : Fin N) :
    AEStronglyMeasurable (fun x ↦ signedSum f m x) μ := by sorry
