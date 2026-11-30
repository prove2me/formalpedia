-- Prove2me | Theorems.hex_4a.hex_ab.Thm_BN_inner_sum
-- name    : BN.inner_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:06.994643+00:00
-- url     : https://prove2.me/theorems/4aabe570-6d11-4aec-a0bb-068b34a746db
-- title:
--   BN: inner sum
-- statement:
--   The BN construction uses the inner sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L436-L442
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L436-L442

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
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem BN.inner_sum {ι : Type*} (s : Finset ι) (B : Matrix V V ℝ)
    (C : ι → Matrix V V ℝ) :
    inner B (∑ a ∈ s, C a) = ∑ a ∈ s, inner B (C a) := by sorry
