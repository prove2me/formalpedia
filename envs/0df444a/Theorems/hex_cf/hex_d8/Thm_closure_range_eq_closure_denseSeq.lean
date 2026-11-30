-- Prove2me | Theorems.hex_cf.hex_d8.Thm_closure_range_eq_closure_denseSeq
-- name    : closure_range_eq_closure_denseSeq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:49:23.749073+00:00
-- url     : https://prove2.me/theorems/cfd8a318-f340-5ce4-a7a3-ccc6e5d5524a
-- title:
--   closure range eq closure dense Seq: closure range eq closure dense Seq
-- statement:
--   The closure range eq closure dense Seq construction uses the closure range eq closure dense Seq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SeparableSpaceSup.lean#L39-L49
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SeparableSpaceSup.lean#L39-L49

import Mathlib.Topology.Bases
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Topology.Order.Lattice
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Definitions.hex_6b.hex_52.Def_SLT_SeparableSpaceSup
set_option autoImplicit false
universe u v
open TopologicalSpace

theorem closure_range_eq_closure_denseSeq {X : Type u} [TopologicalSpace X] [SeparableSpace X] [Nonempty X]
  {E : Type v} [ConditionallyCompleteLattice E] [TopologicalSpace E] [OrderClosedTopology E]
  {f : X → E} (hf : Continuous f) :
  closure (Set.range f) = closure (Set.range (f ∘ denseSeq X)) := by sorry
