-- Prove2me | Theorems.hex_b2.hex_d9.Thm_Contrib_MaxFlowMinCut_max_flow_exists
-- name    : Contrib.MaxFlowMinCut.max_flow_exists
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:22:53.961805+00:00
-- url     : https://prove2.me/theorems/b2d9b654-549a-5c68-a880-818d0a5eb4c8
-- title:
--   Max Flow Min Cut: max flow exists
-- statement:
--   **A maximum-value flow exists.** The flow polytope is compact (closed + bounded
--   in the finite-dimensional space `N → N → ℝ`) and `value` is continuous, so it is attained.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/MaxFlowMinCut.lean#L575-L590
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/MaxFlowMinCut.lean#L575-L590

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

theorem Contrib.MaxFlowMinCut.max_flow_exists (Net : Network N) :
    ∃ F : Flow Net, ∀ F' : Flow Net, F'.value ≤ F.value := by sorry
