-- Prove2me | Theorems.hex_54.hex_cf.Thm_Auto_sum_residue_class
-- name    : Auto.sum_residue_class
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:55:01.979313+00:00
-- url     : https://prove2.me/theorems/54cf722c-8353-58c8-b0a8-d995a0837191
-- title:
--   Auto: sum residue class
-- statement:
--   A residue class of `Finset.range N` is an arithmetic progression.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1971-L1993
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1971-L1993

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap ComplexConjugate

theorem Auto.sum_residue_class {N r : ℕ} (_hr : r < 11) {β : Type*} [AddCommMonoid β]
    (F : ℕ → β) :
    (∑ j ∈ (Finset.range N).filter (fun j ↦ j % 11 = r), F j)
      = ∑ m ∈ Finset.range (classSize N r), F (r + 11 * m) := by sorry
