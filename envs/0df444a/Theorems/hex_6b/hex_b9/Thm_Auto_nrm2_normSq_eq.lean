-- Prove2me | Theorems.hex_6b.hex_b9.Thm_Auto_nrm2_normSq_eq
-- name    : Auto.nrm2_normSq_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:40:59.106682+00:00
-- url     : https://prove2.me/theorems/6bb91053-1be5-50ec-b7ff-2dcc320ee35b
-- title:
--   Auto: nrm2 norm Sq eq
-- statement:
--   The Auto construction uses the nrm2 norm Sq eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2508-L2515
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2508-L2515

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

theorem Auto.nrm2_normSq_eq {N : ℕ} (μ : Measure α) (f : Fin N → α → ℂ) :
    nrm2 μ (fun x ↦ ‖∑ n, f n x‖ ^ 2) = nrm4 μ (fun x ↦ ∑ n, f n x) ^ 2 := by sorry
