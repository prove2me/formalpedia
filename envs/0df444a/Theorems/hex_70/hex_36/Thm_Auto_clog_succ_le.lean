-- Prove2me | Theorems.hex_70.hex_36.Thm_Auto_clog_succ_le
-- name    : Auto.clog_succ_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:57:39.479839+00:00
-- url     : https://prove2.me/theorems/70369d32-7c67-5ad4-9177-7a7cf9064fc0
-- title:
--   Auto: clog succ le
-- statement:
--   The number of dyadic scales, `L = 1 + ⌈log₂ N⌉`, is at most `2 (1 + log N)`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L2252-L2270
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L2252-L2270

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

theorem Auto.clog_succ_le {N : ℕ} (hN : 2 ≤ N) :
    ((Nat.clog 2 N : ℕ) : ℝ) + 1 ≤ 2 * (1 + Real.log N) := by sorry
