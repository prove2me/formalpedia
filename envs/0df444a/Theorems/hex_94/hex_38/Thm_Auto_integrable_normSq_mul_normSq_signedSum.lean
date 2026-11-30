-- Prove2me | Theorems.hex_94.hex_38.Thm_Auto_integrable_normSq_mul_normSq_signedSum
-- name    : Auto.integrable_normSq_mul_normSq_signedSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:35:06.392838+00:00
-- url     : https://prove2.me/theorems/94381d29-6f04-57ca-be12-c9ede28cf9c1
-- title:
--   Auto: integrable norm Sq mul norm Sq signed Sum
-- statement:
--   The Auto construction uses the integrable norm Sq mul norm Sq signed Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1745-L1768
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1745-L1768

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

theorem Auto.integrable_normSq_mul_normSq_signedSum {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) (m : Fin N) :
    Integrable (fun x ↦ ‖f m x‖ ^ 2 * ‖signedSum f m x‖ ^ 2) μ := by sorry
