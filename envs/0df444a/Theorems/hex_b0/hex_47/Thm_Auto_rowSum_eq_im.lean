-- Prove2me | Theorems.hex_b0.hex_47.Thm_Auto_rowSum_eq_im
-- name    : Auto.rowSum_eq_im
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:21:08.614234+00:00
-- url     : https://prove2.me/theorems/b047e4e3-baa8-5df6-9631-fb983fa57efb
-- title:
--   Auto: row Sum eq im
-- statement:
--   Closed form for the row sum:
--   `R_i = Im[\overline{f_i} (∑_{j<i} f_j - ∑_{j>i} f_j)]`, as used just before (2.6).
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L472-L486
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L472-L486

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

theorem Auto.rowSum_eq_im {N : ℕ} (f : Fin N → α → ℂ) (i : Fin N) (x : α) :
    rowSum f i x = (conj (f i x) *
      ((∑ j ∈ Finset.univ.filter (· < i), f j x)
        - ∑ j ∈ Finset.univ.filter (i < ·), f j x)).im := by sorry
