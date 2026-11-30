-- Prove2me | Theorems.hex_a2.hex_40.Thm_BN_motzkinStraus
-- name    : BN.motzkinStraus
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:40:43.039917+00:00
-- url     : https://prove2.me/theorems/a2402149-6f9a-543f-a2d7-8901bde8dfcc
-- title:
--   BN: motzkin Straus
-- statement:
--   **MS06.** Motzkin–Straus: `yᵀ A_G y ≤ (1 - 1/ω(G)) (1ᵀ y)²` for `y ≥ 0`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L406-L432
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L406-L432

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

theorem BN.motzkinStraus {y : V → ℝ} (hy : ∀ i, 0 ≤ y i) :
    y ⬝ᵥ G.adjMatrix ℝ *ᵥ y ≤ turanFactor G * (∑ i, y i) ^ 2 := by sorry
