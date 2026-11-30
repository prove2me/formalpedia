-- Prove2me | Theorems.hex_81.hex_9d.Thm_Auto_nrm4_sq_le_nrm2_bigH
-- name    : Auto.nrm4_sq_le_nrm2_bigH
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:17:59.975545+00:00
-- url     : https://prove2.me/theorems/819d40f6-a243-507a-a6a8-0cc4672b1aba
-- title:
--   Auto: nrm4 sq le nrm2 big H
-- statement:
--   The first half of `nrm4_sq_le`, isolated: `‖∑ f_n‖₄² ≤ ‖S‖₄² + ‖H‖₂`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L3161-L3178
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L3161-L3178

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

theorem Auto.nrm4_sq_le_nrm2_bigH {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) :
    nrm4 μ (fun x ↦ ∑ n, f n x) ^ 2 ≤ nrmS μ f ^ 2 + nrm2 μ (bigH f) := by sorry
