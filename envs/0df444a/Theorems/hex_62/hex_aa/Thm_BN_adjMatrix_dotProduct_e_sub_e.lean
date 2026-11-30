-- Prove2me | Theorems.hex_62.hex_aa.Thm_BN_adjMatrix_dotProduct_e_sub_e
-- name    : BN.adjMatrix_dotProduct_e_sub_e
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:48.121885+00:00
-- url     : https://prove2.me/theorems/62aa3fe8-33e1-49b4-996b-8874bcaf0091
-- title:
--   BN: adj Matrix dot Product e sub e
-- statement:
--   The BN construction uses the adj Matrix dot Product e sub e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L144-L148
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L144-L148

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

theorem BN.adjMatrix_dotProduct_e_sub_e (y : V → ℝ) {i j : V} :
    (e i - e j) ⬝ᵥ G.adjMatrix ℝ *ᵥ y =
      (G.adjMatrix ℝ *ᵥ y) i - (G.adjMatrix ℝ *ᵥ y) j := by sorry
