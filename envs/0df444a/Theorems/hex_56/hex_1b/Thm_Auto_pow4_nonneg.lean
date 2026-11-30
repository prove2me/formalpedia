-- Prove2me | Theorems.hex_56.hex_1b.Thm_Auto_pow4_nonneg
-- name    : Auto.pow4_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:47:06.539142+00:00
-- url     : https://prove2.me/theorems/561b9ea0-2e74-594a-8634-41693885d767
-- title:
--   Auto: pow4 nonneg
-- statement:
--   The Auto construction uses the pow4 nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1240-L1241
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1240-L1241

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

theorem Auto.pow4_nonneg (μ : Measure α) (g : α → ℂ) : 0 ≤ pow4 μ g := by sorry
