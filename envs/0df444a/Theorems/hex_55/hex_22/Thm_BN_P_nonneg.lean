-- Prove2me | Theorems.hex_55.hex_22.Thm_BN_P_nonneg
-- name    : BN.P_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:36.151448+00:00
-- url     : https://prove2.me/theorems/55227304-210a-4a96-abd8-94c00791a591
-- title:
--   BN: P nonneg
-- statement:
--   `P(x) ≥ 0` for `x ≥ 0` when the nodes are positive and nondecreasing and the
--   weights are positive.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Signs.lean#L177-L189
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Signs.lean#L177-L189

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

theorem BN.P_nonneg (hq : ∀ i, 0 < q i) (ht : ∀ i, 0 < t i) (hmono : Monotone t)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ P t q x := by sorry
