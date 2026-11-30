-- Prove2me | Theorems.hex_ab.hex_1c.Thm_BN_laplacianCoeff_smul_sq
-- name    : BN.laplacianCoeff_smul_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:23.605255+00:00
-- url     : https://prove2.me/theorems/ab1ce0ba-f858-493c-aae7-e7481c1bcec9
-- title:
--   BN: laplacian Coeff smul sq
-- statement:
--   The BN construction uses the laplacian Coeff smul sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L239-L258
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L239-L258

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
omit [Fintype n] [DecidableEq n]

theorem BN.laplacianCoeff_smul_sq (c : ℝ) (hc : 0 ≤ c) (X : Matrix n n ℝ) (i j : n) :
    laplacianCoeff ((c ^ 2) • X) i j = c ^ 4 * laplacianCoeff X i j := by sorry
