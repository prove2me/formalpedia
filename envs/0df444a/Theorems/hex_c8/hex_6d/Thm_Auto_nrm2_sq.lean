-- Prove2me | Theorems.hex_c8.hex_6d.Thm_Auto_nrm2_sq
-- name    : Auto.nrm2_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:41:09.00285+00:00
-- url     : https://prove2.me/theorems/c86de672-97c3-41eb-8505-9d7f4dbd713b
-- title:
--   Auto: nrm2 sq
-- statement:
--   The Auto construction uses the nrm2 sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2375-L2378
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2375-L2378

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

theorem Auto.nrm2_sq (μ : Measure α) (h : α → ℝ) : nrm2 μ h ^ 2 = ∫ x, h x ^ 2 ∂μ := by sorry
