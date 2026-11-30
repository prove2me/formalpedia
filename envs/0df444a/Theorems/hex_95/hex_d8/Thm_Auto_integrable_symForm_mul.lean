-- Prove2me | Theorems.hex_95.hex_d8.Thm_Auto_integrable_symForm_mul
-- name    : Auto.integrable_symForm_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:52:58.350585+00:00
-- url     : https://prove2.me/theorems/95d8009e-16a2-5fcc-872b-71210809becf
-- title:
--   Auto: integrable sym Form mul
-- statement:
--   The Auto construction uses the integrable sym Form mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L943-L951
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L943-L951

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

theorem Auto.integrable_symForm_mul {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) (i j k l : Fin N) :
    Integrable (fun x ↦ symForm f i j x * symForm f k l x) μ := by sorry
