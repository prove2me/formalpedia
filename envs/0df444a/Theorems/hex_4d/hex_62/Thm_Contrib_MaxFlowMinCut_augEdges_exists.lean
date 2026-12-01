-- Prove2me | Theorems.hex_4d.hex_62.Thm_Contrib_MaxFlowMinCut_augEdges_exists
-- name    : Contrib.MaxFlowMinCut.augEdges_exists
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:22:54.708334+00:00
-- url     : https://prove2.me/theorems/4d624f5a-30a0-5df2-b88c-887386e37d07
-- title:
--   Max Flow Min Cut: aug Edges exists
-- statement:
--   **Augmenting edge-set kernel.** If the sink is residual-reachable, a
--   simple residual `s→t` path yields a finite set `P` of directed residual edges with a uniform slack
--   `δ > 0`, no 2-cycles, and unit `s`-to-`t` degree balance (source has net out-degree `+1`, sink
--   `−1`, every other node balanced). This is pure path combinatorics — no flow content.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/MaxFlowMinCut.lean#L598-L645
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/MaxFlowMinCut.lean#L598-L645

module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Chain
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.Continuity
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.MetricSpace.Bounded
public import Definitions.hex_b3.hex_fa.Def_LeanPool_MaxFlowMinCut
set_option autoImplicit true
@[expose] public section
public section
open Contrib Contrib.MaxFlowMinCut
open Finset
variable {N : Type*} [Fintype N] [DecidableEq N]

theorem Contrib.MaxFlowMinCut.augEdges_exists {Net : Network N} (F : Flow Net) (hreach : Reaches Net F Net.t) :
    ∃ (P : Finset (N × N)) (δ : ℝ), 0 < δ ∧
      (∀ p ∈ P, δ ≤ Net.cap p.1 p.2 - F.f p.1 p.2) ∧
      (∀ u v, (u, v) ∈ P → (v, u) ∉ P) ∧
      (∀ u, (∑ v, (if (u, v) ∈ P then (1 : ℝ) else 0))
              - (∑ v, if (v, u) ∈ P then (1 : ℝ) else 0)
            = (if u = Net.s then 1 else 0) - (if u = Net.t then 1 else 0)) := by sorry
