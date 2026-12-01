-- Prove2me | Theorems.hex_81.hex_30.Thm_Contrib_MaxFlowMinCut_t_not_reachable_of_max
-- name    : Contrib.MaxFlowMinCut.t_not_reachable_of_max
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:22:55.341888+00:00
-- url     : https://prove2.me/theorems/8130bb21-2f2c-52a9-98dd-304b332e27e8
-- title:
--   Max Flow Min Cut: t not reachable of max
-- statement:
--   **Maximality ⇒ sink unreachable.** Given the augmenting edge-set,
--   the pushed flow `F' = F + δ·(P − Pᵀ)` is feasible with value `F.value + δ > F.value`,
--   contradicting maximality.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/MaxFlowMinCut.lean#L650-L701
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/MaxFlowMinCut.lean#L650-L701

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

theorem Contrib.MaxFlowMinCut.t_not_reachable_of_max {Net : Network N} (F : Flow Net)
    (hmax : ∀ F' : Flow Net, F'.value ≤ F.value) :
    Net.t ∉ reachableSet F := by sorry
