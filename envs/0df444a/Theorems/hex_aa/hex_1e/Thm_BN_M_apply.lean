-- Prove2me | Theorems.hex_aa.hex_1e.Thm_BN_M_apply
-- name    : BN.M_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:18:43.068052+00:00
-- url     : https://prove2.me/theorems/aa1e2b24-a5eb-58fe-8231-c0d05a647d53
-- title:
--   BN: M apply
-- statement:
--   The BN construction uses the M apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L54-L59
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L54-L59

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

theorem BN.M_apply (X : Matrix n n ℝ) (a b : n) :
    M X a b =
      X a b * X a b +
        ∑ i, ∑ j, laplacianCoeff X i j *
          vecMulVec (e i - e j) (e i - e j) a b := by sorry
