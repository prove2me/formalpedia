-- Prove2me | Theorems.hex_71.hex_f0.Thm_BN_inner_ones_M
-- name    : BN.inner_ones_M
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:42:22.321906+00:00
-- url     : https://prove2.me/theorems/71f07fa2-1eb4-51f4-8c94-166ca150ede8
-- title:
--   BN: inner ones M
-- statement:
--   The BN construction uses the inner ones M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L196-L203
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L196-L203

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

theorem BN.inner_ones_M (X : Matrix n n ℝ) :
    inner (ones : Matrix n n ℝ) (M X) = inner X X := by sorry
