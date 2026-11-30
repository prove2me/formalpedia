-- Prove2me | Theorems.hex_66.hex_b3.Thm_BN_sum_sq_sub_sum_sq_le
-- name    : BN.sum_sq_sub_sum_sq_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:39:31.40038+00:00
-- url     : https://prove2.me/theorems/66b353cd-836d-4a99-bd3a-c9510fbcfdde
-- title:
--   BN: sum sq sub sum sq le
-- statement:
--   **MS05.** If `k ≥ 1` then `(∑ y)² - ∑ y² ≤ (1 - 1/k) (∑ y)²`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L66-L70
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L66-L70

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Definitions.hex_25.hex_a9.Def_BN_MS_Basic
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem BN.sum_sq_sub_sum_sq_le {ι : Type*} [Fintype ι] (y : ι → ℝ)
    (hk : 1 ≤ Fintype.card ι) :
    (∑ i, y i) ^ 2 - ∑ i, y i ^ 2 ≤
      (1 - 1 / (Fintype.card ι : ℝ)) * (∑ i, y i) ^ 2 := by sorry
