-- Prove2me | Theorems.hex_cd.hex_60.Thm_Auto_distSum_eq_nested
-- name    : Auto.distSum_eq_nested
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:18:30.739365+00:00
-- url     : https://prove2.me/theorems/cd6029dc-1deb-5963-91ac-aa7150c3269d
-- title:
--   Auto: dist Sum eq nested
-- statement:
--   The distinct-quadruple sum agrees with the inner double sum over indices avoiding the
--   outer pair, because the diagonal terms of `G` vanish.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L755-L781
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L755-L781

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

theorem Auto.distSum_eq_nested {N : ℕ} (f : Fin N → α → ℂ) (x : α) :
    distSum f x = ∑ i, ∑ j, symForm f i j x *
      ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j),
        ∑ l ∈ Finset.univ.filter (fun l ↦ l ≠ i ∧ l ≠ j), symForm f k l x := by sorry
