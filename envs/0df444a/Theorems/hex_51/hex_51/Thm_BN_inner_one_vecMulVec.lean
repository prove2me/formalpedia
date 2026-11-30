-- Prove2me | Theorems.hex_51.hex_51.Thm_BN_inner_one_vecMulVec
-- name    : BN.inner_one_vecMulVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:41:41.657827+00:00
-- url     : https://prove2.me/theorems/5151934d-db12-543b-b3bb-40b2c885b607
-- title:
--   BN: inner one vec Mul Vec
-- statement:
--   The BN construction uses the inner one vec Mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L454-L460
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L454-L460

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
omit [DecidableEq V]

theorem BN.inner_one_vecMulVec (p : V → ℝ) :
    inner (of fun _ _ => (1 : ℝ)) (vecMulVec p p) = (∑ i, p i) ^ 2 := by sorry
