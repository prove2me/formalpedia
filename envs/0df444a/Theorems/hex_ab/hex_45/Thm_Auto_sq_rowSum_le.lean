-- Prove2me | Theorems.hex_ab.hex_45.Thm_Auto_sq_rowSum_le
-- name    : Auto.sq_rowSum_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:21:42.934586+00:00
-- url     : https://prove2.me/theorems/ab458ce6-1ad0-5984-a6eb-949dd9cfd883
-- title:
--   Auto: sq row Sum le
-- statement:
--   Pointwise bound on the row sum, giving (2.6): `R_i^2 ≤ |f_i|^2 |∑_{j<i} f_j -
--   ∑_{j>i} f_j|^2`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L490-L500
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L490-L500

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

theorem Auto.sq_rowSum_le {N : ℕ} (f : Fin N → α → ℂ) (i : Fin N) (x : α) :
    rowSum f i x ^ 2 ≤ ‖f i x‖ ^ 2 *
      ‖(∑ j ∈ Finset.univ.filter (· < i), f j x)
        - ∑ j ∈ Finset.univ.filter (i < ·), f j x‖ ^ 2 := by sorry
