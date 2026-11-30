-- Prove2me | Theorems.hex_84.hex_b9.Thm_Auto_integrable_pow4_sqFun
-- name    : Auto.integrable_pow4_sqFun
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:59:24.957451+00:00
-- url     : https://prove2.me/theorems/84b9cc14-d22f-5831-93b3-0c67054024a7
-- title:
--   Auto: integrable pow4 sq Fun
-- statement:
--   The Auto construction uses the integrable pow4 sq Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2603-L2609
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2603-L2609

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

theorem Auto.integrable_pow4_sqFun {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) : Integrable (fun x ↦ (sqFun f x ^ 2) ^ 2) μ := by sorry
