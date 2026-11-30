-- Prove2me | Theorems.hex_97.hex_e3.Thm_Auto_integrable_distSum
-- name    : Auto.integrable_distSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:29:29.155443+00:00
-- url     : https://prove2.me/theorems/97e3eee0-dbfd-5d8f-947c-28efca321ae2
-- title:
--   Auto: integrable dist Sum
-- statement:
--   The Auto construction uses the integrable dist Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L970-L977
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L970-L977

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

theorem Auto.integrable_distSum {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) : Integrable (fun x ↦ distSum f x) μ := by sorry
