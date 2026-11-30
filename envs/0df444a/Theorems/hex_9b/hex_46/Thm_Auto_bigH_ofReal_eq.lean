-- Prove2me | Theorems.hex_9b.hex_46.Thm_Auto_bigH_ofReal_eq
-- name    : Auto.bigH_ofReal_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:35:51.730631+00:00
-- url     : https://prove2.me/theorems/9b46cb74-10c7-5fda-905c-a8d25339f67d
-- title:
--   Auto: big H of Real eq
-- statement:
--   `H` as an off-diagonal double sum.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2048-L2070
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2048-L2070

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
omit [MeasurableSpace α]

theorem Auto.bigH_ofReal_eq {N : ℕ} (f : Fin N → α → ℂ) (x : α) :
    ((bigH f x : ℝ) : ℂ) = ∑ a : Fin N, ∑ b : Fin N,
      (if a = b then 0 else f a x * conj (f b x)) := by sorry
