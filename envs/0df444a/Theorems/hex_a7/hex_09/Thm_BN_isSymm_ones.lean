-- Prove2me | Theorems.hex_a7.hex_09.Thm_BN_isSymm_ones
-- name    : BN.isSymm_ones
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:41:44.712052+00:00
-- url     : https://prove2.me/theorems/a709d89c-2671-571c-84b4-e850096c0530
-- title:
--   BN: is Symm ones
-- statement:
--   The BN construction uses the is Symm ones property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L158-L160
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L158-L160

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
omit [Fintype n] [DecidableEq n] [LinearOrder n]

theorem BN.isSymm_ones : (ones : Matrix n n ℝ).IsSymm := by sorry
