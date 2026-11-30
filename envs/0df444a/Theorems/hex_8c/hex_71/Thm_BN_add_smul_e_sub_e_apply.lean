-- Prove2me | Theorems.hex_8c.hex_71.Thm_BN_add_smul_e_sub_e_apply
-- name    : BN.add_smul_e_sub_e_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:47:25.831125+00:00
-- url     : https://prove2.me/theorems/8c71abfc-a845-5edf-a059-025701d13c7c
-- title:
--   BN: add smul e sub e apply
-- statement:
--   The BN construction uses the add smul e sub e apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L92-L100
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L92-L100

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
omit [Fintype V]

theorem BN.add_smul_e_sub_e_apply {i j : V} (hne : i ≠ j) (y : V → ℝ) (t : ℝ) (k : V) :
    (y + t • (e i - e j)) k =
      if k = i then y i + t else if k = j then y j - t else y k := by sorry
