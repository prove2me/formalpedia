-- Prove2me | Theorems.hex_d8.hex_d3.Thm_Auto_integrable_sum_sq_symForm
-- name    : Auto.integrable_sum_sq_symForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:30:02.708236+00:00
-- url     : https://prove2.me/theorems/d8d333a6-f717-5f0e-abd8-99f863335556
-- title:
--   Auto: integrable sum sq sym Form
-- statement:
--   The Auto construction uses the integrable sum sq sym Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1032-L1041
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1032-L1041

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

theorem Auto.integrable_sum_sq_symForm {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) :
    Integrable (fun x ↦ ∑ i, ∑ j, symForm f i j x ^ 2) μ := by sorry
