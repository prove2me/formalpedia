-- Prove2me | Theorems.hex_8d.hex_c6.Thm_Auto_nrm2_sqFun_eq
-- name    : Auto.nrm2_sqFun_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:41:22.867079+00:00
-- url     : https://prove2.me/theorems/8dc65b16-af2c-5a4b-8bd3-cd612d4378ba
-- title:
--   Auto: nrm2 sq Fun eq
-- statement:
--   The Auto construction uses the nrm2 sq Fun eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2517-L2524
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2517-L2524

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

theorem Auto.nrm2_sqFun_eq {N : ℕ} (μ : Measure α) (f : Fin N → α → ℂ) :
    nrm2 μ (fun x ↦ sqFun f x ^ 2) = nrmS μ f ^ 2 := by sorry
