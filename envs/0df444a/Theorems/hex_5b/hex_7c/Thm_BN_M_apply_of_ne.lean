-- Prove2me | Theorems.hex_5b.hex_7c.Thm_BN_M_apply_of_ne
-- name    : BN.M_apply_of_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:31:31.172373+00:00
-- url     : https://prove2.me/theorems/5b7cc0d2-1bdd-599a-b305-a4743c4b36c0
-- title:
--   BN: M apply of ne
-- statement:
--   For `i ≠ j` and symmetric `X`, `M X i j = (max (X i j) 0)²`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L114-L129
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L114-L129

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

theorem BN.M_apply_of_ne (X : Matrix n n ℝ) (hX : X.IsSymm) {i j : n} (hij : i ≠ j) :
    M X i j = posPart X i j ^ 2 := by sorry
