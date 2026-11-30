-- Prove2me | Theorems.hex_4c.hex_2d.Thm_BN_add_smul_e_sub_e_mem_stdSimplex
-- name    : BN.add_smul_e_sub_e_mem_stdSimplex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:35.38196+00:00
-- url     : https://prove2.me/theorems/4c2d4119-a489-5c49-b808-8b8c9e29e85f
-- title:
--   BN: add smul e sub e mem std Simplex
-- statement:
--   The BN construction uses the add smul e sub e mem std Simplex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L108-L119
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L108-L119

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

theorem BN.add_smul_e_sub_e_mem_stdSimplex {i j : V} (hne : i ≠ j)
    {y : V → ℝ} (hy : y ∈ stdSimplex ℝ V) {t : ℝ}
    (hti : 0 ≤ y i + t) (htj : 0 ≤ y j - t) :
    y + t • (e i - e j) ∈ stdSimplex ℝ V := by sorry
