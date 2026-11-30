-- Prove2me | Theorems.hex_4b.hex_19.Thm_BN_P_expand
-- name    : BN.P_expand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:13.019611+00:00
-- url     : https://prove2.me/theorems/4b19951e-ce12-5b74-b451-5c7844df4c39
-- title:
--   BN: P expand
-- statement:
--   Algebraic expansion of `P` into a linear term, a sum of truncated-square
--   defects, and a pairwise increment.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Signs.lean#L98-L135
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Signs.lean#L98-L135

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

theorem BN.P_expand (x : ℝ) :
    P t q x =
      a0 t q * x +
        ∑ i, q i * t i * (x ^ 2 - truncSq (t i) x) +
          ∑ i, ∑ j ∈ univ.filter (fun j ↦ i < j),
            q i * q j * (t j - t i) *
              (truncSq (t i) x - truncSq (t j) x) := by sorry
