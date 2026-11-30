-- Prove2me | Theorems.hex_92.hex_9d.Thm_BN_inner_ones_vecMulVec_sub_single
-- name    : BN.inner_ones_vecMulVec_sub_single
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:16.758339+00:00
-- url     : https://prove2.me/theorems/929d9188-6d9e-4a38-857d-90fa62bf052a
-- title:
--   BN: inner ones vec Mul Vec sub single
-- statement:
--   The BN construction uses the inner ones vec Mul Vec sub single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L174-L179
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L174-L179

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
omit [LinearOrder n]

theorem BN.inner_ones_vecMulVec_sub_single (i j : n) :
    inner (ones : Matrix n n ℝ) (vecMulVec (e i - e j) (e i - e j)) = 0 := by sorry
