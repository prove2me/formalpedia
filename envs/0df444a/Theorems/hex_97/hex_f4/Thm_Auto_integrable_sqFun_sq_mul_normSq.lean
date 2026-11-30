-- Prove2me | Theorems.hex_97.hex_f4.Thm_Auto_integrable_sqFun_sq_mul_normSq
-- name    : Auto.integrable_sqFun_sq_mul_normSq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:06:12.850287+00:00
-- url     : https://prove2.me/theorems/97f499a7-e0c2-57d6-b6f4-c94de9703c2b
-- title:
--   Auto: integrable sq Fun sq mul norm Sq
-- statement:
--   The Auto construction uses the integrable sq Fun sq mul norm Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2611-L2621
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2611-L2621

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

theorem Auto.integrable_sqFun_sq_mul_normSq {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    {g : α → ℂ} (hf : ∀ n, MemLp (f n) 4 μ) (hg : MemLp g 4 μ) :
    Integrable (fun x ↦ sqFun f x ^ 2 * ‖g x‖ ^ 2) μ := by sorry
