-- Prove2me | Theorems.hex_d0.hex_d9.Thm_Auto_sqFun_phaseChange
-- name    : Auto.sqFun_phaseChange
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:42:17.80914+00:00
-- url     : https://prove2.me/theorems/d0d9d69f-ee3b-5b20-8e23-761c7282cf55
-- title:
--   Auto: sq Fun phase Change
-- statement:
--   The Auto construction uses the sq Fun phase Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2566-L2568
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2566-L2568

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

theorem Auto.sqFun_phaseChange {N : ℕ} (f : Fin N → α → ℂ) (c : Fin N → ℂ)
    (hc : ∀ n, ‖c n‖ = 1) (x : α) : sqFun (phaseChange f c) x = sqFun f x := by sorry
