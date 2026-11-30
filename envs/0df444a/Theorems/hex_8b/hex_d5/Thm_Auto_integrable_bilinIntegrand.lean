-- Prove2me | Theorems.hex_8b.hex_d5.Thm_Auto_integrable_bilinIntegrand
-- name    : Auto.integrable_bilinIntegrand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:31:28.709033+00:00
-- url     : https://prove2.me/theorems/8bd5dc37-84ed-5400-8d88-47f4a2ee2e90
-- title:
--   Auto: integrable bilin Integrand
-- statement:
--   The Auto construction uses the integrable bilin Integrand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1557-L1560
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1557-L1560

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

theorem Auto.integrable_bilinIntegrand {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) (n n' : Fin N) :
    Integrable (fun x ↦ ∑ m, f m x * f n x * conj (f m x * f n' x)) μ := by sorry
