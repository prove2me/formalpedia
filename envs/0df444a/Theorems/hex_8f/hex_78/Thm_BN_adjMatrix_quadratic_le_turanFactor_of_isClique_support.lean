-- Prove2me | Theorems.hex_8f.hex_78.Thm_BN_adjMatrix_quadratic_le_turanFactor_of_isClique_support
-- name    : BN.adjMatrix_quadratic_le_turanFactor_of_isClique_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:39:43.337133+00:00
-- url     : https://prove2.me/theorems/8f78d46e-0d5b-5dd7-aa93-02d2e0e7881d
-- title:
--   BN: adj Matrix quadratic le turan Factor of is Clique support
-- statement:
--   The BN construction uses the adj Matrix quadratic le turan Factor of is Clique support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L353-L391
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L353-L391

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

theorem BN.adjMatrix_quadratic_le_turanFactor_of_isClique_support
    {y : V → ℝ} (hy : y ∈ stdSimplex ℝ V)
    (hc : G.IsClique {v | y v ≠ 0}) :
    y ⬝ᵥ G.adjMatrix ℝ *ᵥ y ≤ turanFactor G := by sorry
