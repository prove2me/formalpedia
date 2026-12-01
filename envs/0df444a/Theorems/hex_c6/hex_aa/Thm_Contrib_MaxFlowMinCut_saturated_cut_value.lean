-- Prove2me | Theorems.hex_c6.hex_aa.Thm_Contrib_MaxFlowMinCut_saturated_cut_value
-- name    : Contrib.MaxFlowMinCut.saturated_cut_value
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:22:38.40901+00:00
-- url     : https://prove2.me/theorems/c6aaf14a-20aa-5fc8-a760-5066ced4cdac
-- title:
--   Max Flow Min Cut: saturated cut value
-- statement:
--   **Saturated-cut value.** If every edge leaving `S` is saturated, then the flow
--   value equals the cut capacity. No augmenting paths — pure flow/cut accounting.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/MaxFlowMinCut.lean#L490-L501
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/MaxFlowMinCut.lean#L490-L501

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

theorem Contrib.MaxFlowMinCut.saturated_cut_value {Net : Network N} (F : Flow Net) (S : Finset N)
    (hs : Net.s ∈ S) (ht : Net.t ∉ S)
    (hsat : ∀ u ∈ S, ∀ v ∉ S, F.f u v = Net.cap u v) :
    F.value = (⟨S, hs, ht⟩ : Cut Net).capacity := by sorry
