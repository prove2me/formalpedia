-- Prove2me | Theorems.hex_94.hex_0f.Thm_BN_ite_neg_sq_eq_min_sq
-- name    : BN.ite_neg_sq_eq_min_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:17.601505+00:00
-- url     : https://prove2.me/theorems/940fc308-6d3d-4f8b-bed4-d42edaafcb56
-- title:
--   BN: ite neg sq eq min sq
-- statement:
--   The BN construction uses the ite neg sq eq min sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L207-L212
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L207-L212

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

theorem BN.ite_neg_sq_eq_min_sq (x : ℝ) :
    (if x < 0 then x ^ 2 else 0) = (min x 0) ^ 2 := by sorry
