-- Prove2me | Theorems.hex_6c.hex_2a.Thm_BN_inner_vecMulVec
-- name    : BN.inner_vecMulVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:48:46.435697+00:00
-- url     : https://prove2.me/theorems/6c2acad3-64ca-518b-a0c3-8a0037943512
-- title:
--   BN: inner vec Mul Vec
-- statement:
--   The BN construction uses the inner vec Mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L445-L451
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L445-L451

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

theorem BN.inner_vecMulVec (B : Matrix V V ℝ) (p : V → ℝ) :
    inner B (vecMulVec p p) = p ⬝ᵥ B *ᵥ p := by sorry
