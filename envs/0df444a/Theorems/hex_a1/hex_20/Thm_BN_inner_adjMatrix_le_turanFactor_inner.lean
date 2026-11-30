-- Prove2me | Theorems.hex_a1.hex_20.Thm_BN_inner_adjMatrix_le_turanFactor_inner
-- name    : BN.inner_adjMatrix_le_turanFactor_inner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:41:42.555848+00:00
-- url     : https://prove2.me/theorems/a1205c6a-8585-57af-bb3e-8cc887b99ab0
-- title:
--   BN: inner adj Matrix le turan Factor inner
-- statement:
--   **MS07.** Completely positive Motzkin–Straus:
--   `⟨A_G, C⟩ ≤ (1 - 1/ω(G)) ⟨J, C⟩` for `C` completely positive.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L464-L481
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/MS/Basic.lean#L464-L481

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

theorem BN.inner_adjMatrix_le_turanFactor_inner {C : Matrix V V ℝ}
    (hC : IsCompletelyPositive C) :
    inner (G.adjMatrix ℝ) C ≤
      turanFactor G * inner (of fun _ _ => (1 : ℝ)) C := by sorry
