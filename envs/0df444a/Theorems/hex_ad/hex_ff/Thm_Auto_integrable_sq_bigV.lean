-- Prove2me | Theorems.hex_ad.hex_ff.Thm_Auto_integrable_sq_bigV
-- name    : Auto.integrable_sq_bigV
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:25:55.356638+00:00
-- url     : https://prove2.me/theorems/adff26a6-2607-5103-9178-a6389a2a1cc6
-- title:
--   Auto: integrable sq big V
-- statement:
--   The Auto construction uses the integrable sq big V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1016-L1023
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1016-L1023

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

theorem Auto.integrable_sq_bigV {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) : Integrable (fun x ↦ bigV f x ^ 2) μ := by sorry
