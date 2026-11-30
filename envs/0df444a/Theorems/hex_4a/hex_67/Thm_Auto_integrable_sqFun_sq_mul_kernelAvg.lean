-- Prove2me | Theorems.hex_4a.hex_67.Thm_Auto_integrable_sqFun_sq_mul_kernelAvg
-- name    : Auto.integrable_sqFun_sq_mul_kernelAvg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:47:32.894116+00:00
-- url     : https://prove2.me/theorems/4a678565-d1d2-584c-9798-104bb541fc60
-- title:
--   Auto: integrable sq Fun sq mul kernel Avg
-- statement:
--   The Auto construction uses the integrable sq Fun sq mul kernel Avg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1770-L1783
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1770-L1783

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

theorem Auto.integrable_sqFun_sq_mul_kernelAvg {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) :
    Integrable (fun x ↦ sqFun f x ^ 2 *
      ∫ θ in (0:ℝ)..1, |hilbertKernel N θ| * ‖phaseSum f θ x‖ ^ 2) μ := by sorry
