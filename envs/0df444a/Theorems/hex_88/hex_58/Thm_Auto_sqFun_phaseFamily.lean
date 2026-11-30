-- Prove2me | Theorems.hex_88.hex_58.Thm_Auto_sqFun_phaseFamily
-- name    : Auto.sqFun_phaseFamily
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:56:32.618011+00:00
-- url     : https://prove2.me/theorems/8858d818-45ea-5877-b788-4f5ad01b9200
-- title:
--   Auto: sq Fun phase Family
-- statement:
--   The Auto construction uses the sq Fun phase Family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2322-L2324
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2322-L2324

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
omit [MeasurableSpace α]

theorem Auto.sqFun_phaseFamily {N : ℕ} (f : Fin N → α → ℂ) (θ : ℝ) (x : α) :
    sqFun (phaseFamily f θ) x = sqFun f x := by sorry
