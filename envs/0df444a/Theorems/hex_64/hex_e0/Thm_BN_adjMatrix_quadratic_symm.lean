-- Prove2me | Theorems.hex_64.hex_e0.Thm_BN_adjMatrix_quadratic_symm
-- name    : BN.adjMatrix_quadratic_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:57.281733+00:00
-- url     : https://prove2.me/theorems/64e0a855-61e8-405c-9564-9d672b9b1bac
-- title:
--   BN: adj Matrix quadratic symm
-- statement:
--   The BN construction uses the adj Matrix quadratic symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L151-L153
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L151-L153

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

theorem BN.adjMatrix_quadratic_symm (y d : V → ℝ) :
    y ⬝ᵥ G.adjMatrix ℝ *ᵥ d = d ⬝ᵥ G.adjMatrix ℝ *ᵥ y := by sorry
