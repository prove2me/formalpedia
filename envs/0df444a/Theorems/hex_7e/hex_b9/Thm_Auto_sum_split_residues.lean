-- Prove2me | Theorems.hex_7e.hex_b9.Thm_Auto_sum_split_residues
-- name    : Auto.sum_split_residues
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:55:30.501342+00:00
-- url     : https://prove2.me/theorems/7eb9bbe2-abfc-59c4-84b9-eae149bb5839
-- title:
--   Auto: sum split residues
-- statement:
--   Every sum over `Finset.range N` splits into the eleven residue classes.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1996-L2002
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1996-L2002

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

theorem Auto.sum_split_residues {N : ℕ} {β : Type*} [AddCommMonoid β] (F : ℕ → β) :
    (∑ j ∈ Finset.range N, F j)
      = ∑ r ∈ Finset.range 11, ∑ m ∈ Finset.range (classSize N r), F (r + 11 * m) := by sorry
