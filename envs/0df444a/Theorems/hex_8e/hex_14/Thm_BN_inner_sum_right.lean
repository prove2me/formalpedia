-- Prove2me | Theorems.hex_8e.hex_14.Thm_BN_inner_sum_right
-- name    : BN.inner_sum_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:04.962705+00:00
-- url     : https://prove2.me/theorems/8e148d47-7c11-508d-a774-ccc9cc523932
-- title:
--   BN: inner sum right
-- statement:
--   The BN construction uses the inner sum right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L152-L155
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L152-L155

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
omit [DecidableEq n] [LinearOrder n]

theorem BN.inner_sum_right {ι : Type*} (B : Matrix n n ℝ) (s : Finset ι)
    (f : ι → Matrix n n ℝ) :
    inner B (∑ i ∈ s, f i) = ∑ i ∈ s, inner B (f i) := by sorry
