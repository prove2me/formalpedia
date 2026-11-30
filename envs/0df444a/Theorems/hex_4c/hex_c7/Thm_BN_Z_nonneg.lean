-- Prove2me | Theorems.hex_4c.hex_c7.Thm_BN_Z_nonneg
-- name    : BN.Z_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:11.162978+00:00
-- url     : https://prove2.me/theorems/4cc77c49-7729-5092-88b0-43b3b34ec3cc
-- title:
--   BN: Z nonneg
-- statement:
--   `Z(x) = γ x² + (γ + a₀) h(x)` is nonnegative for `x ≥ 0`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Signs.lean#L49-L53
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Signs.lean#L49-L53

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_e6.hex_28.Def_BN_Kernel_Signs
set_option autoImplicit true
open BN
open Finset
open scoped BigOperators
noncomputable section
variable {k : ℕ} (t q : Fin k → ℝ)

theorem BN.Z_nonneg (γ : ℝ) (hq : ∀ i, 0 < q i) (hγ : 0 < γ) {x : ℝ} (_hx : 0 ≤ x) :
    0 ≤ Z t q γ x := by sorry
