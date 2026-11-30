-- Prove2me | Theorems.hex_c6.hex_37.Thm_Auto_memLp_sqFun
-- name    : Auto.memLp_sqFun
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:40:47.981717+00:00
-- url     : https://prove2.me/theorems/c637d519-4f8d-5383-9e7f-63f2899a3187
-- title:
--   Auto: mem Lp sq Fun
-- statement:
--   The square function of an `L^4` family lies in `L^4`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1260-L1279
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1260-L1279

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

theorem Auto.memLp_sqFun {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) : MemLp (sqFun f) 4 μ := by sorry
