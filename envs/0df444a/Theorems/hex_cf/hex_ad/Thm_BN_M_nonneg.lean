-- Prove2me | Theorems.hex_cf.hex_ad.Thm_BN_M_nonneg
-- name    : BN.M_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:02.212493+00:00
-- url     : https://prove2.me/theorems/cfada491-a9b3-5383-8ccc-d9707943f56c
-- title:
--   BN: M nonneg
-- statement:
--   The BN construction uses the M nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L139-L147
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L139-L147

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

theorem BN.M_nonneg {X : Matrix n n ℝ} (hX : X.PosSemidef) (i j : n) : 0 ≤ M X i j := by sorry
