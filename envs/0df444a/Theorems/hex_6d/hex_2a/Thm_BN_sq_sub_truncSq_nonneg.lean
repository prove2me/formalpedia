-- Prove2me | Theorems.hex_6d.hex_2a.Thm_BN_sq_sub_truncSq_nonneg
-- name    : BN.sq_sub_truncSq_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:27.948353+00:00
-- url     : https://prove2.me/theorems/6d2aede9-58fa-4c6a-93ed-6266efc07b6d
-- title:
--   BN: sq sub trunc Sq nonneg
-- statement:
--   For `x ≥ 0` and `0 < tᵢ`, one has `0 ≤ x² - (x - tᵢ)₊²`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Signs.lean#L140-L154
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Signs.lean#L140-L154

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

theorem BN.sq_sub_truncSq_nonneg {ti x : ℝ} (hx : 0 ≤ x) (hti : 0 < ti) :
    0 ≤ x ^ 2 - truncSq ti x := by sorry
