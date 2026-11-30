-- Prove2me | Theorems.hex_95.hex_cb.Thm_BN_M_smul_sq
-- name    : BN.M_smul_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:26.650795+00:00
-- url     : https://prove2.me/theorems/95cb602d-52d1-42f7-b6bf-d4dfbacf0e24
-- title:
--   BN: M smul sq
-- statement:
--   `M (c² • X) = c⁴ • M X` for `c ≥ 0`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L261-L275
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L261-L275

import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Lattice
import Definitions.hex_32.hex_95.Def_BN_M_Basic
set_option autoImplicit true
open BN
open Matrix Finset
open scoped Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
noncomputable section

theorem BN.M_smul_sq {c : ℝ} (hc : 0 ≤ c) (X : Matrix n n ℝ) :
    M ((c ^ 2) • X) = (c ^ 4) • M X := by sorry
