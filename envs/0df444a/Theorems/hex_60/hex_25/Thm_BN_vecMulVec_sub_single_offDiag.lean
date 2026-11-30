-- Prove2me | Theorems.hex_60.hex_25.Thm_BN_vecMulVec_sub_single_offDiag
-- name    : BN.vecMulVec_sub_single_offDiag
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:29:24.88967+00:00
-- url     : https://prove2.me/theorems/6025c057-7ecd-514d-8b17-fab775339db0
-- title:
--   BN: vec Mul Vec sub single off Diag
-- statement:
--   Off-diagonal entries of `vecMulVec (e p - e q) (e p - e q)`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L65-L84
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L65-L84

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
omit [Fintype n] [LinearOrder n]

theorem BN.vecMulVec_sub_single_offDiag {p q i j : n} (hij : i ≠ j) :
    vecMulVec (e p - e q) (e p - e q) i j =
      if p = i ∧ q = j then (-1 : ℝ)
      else if p = j ∧ q = i then -1
      else 0 := by sorry
