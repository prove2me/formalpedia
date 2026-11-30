-- Prove2me | Theorems.hex_c7.hex_d2.Thm_Auto_memLp_phaseCombination
-- name    : Auto.memLp_phaseCombination
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:29:56.533622+00:00
-- url     : https://prove2.me/theorems/c7d2db89-c7c7-5aff-b70a-5a6cdb2fb407
-- title:
--   Auto: mem Lp phase Combination
-- statement:
--   The `L^4` membership of a phase-changed sum.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1282-L1285
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1282-L1285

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

theorem Auto.memLp_phaseCombination {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) (c : Fin N → ℂ) :
    MemLp (fun x ↦ ∑ n, c n * f n x) 4 μ := by sorry
