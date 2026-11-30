-- Prove2me | Theorems.hex_bb.hex_4e.Thm_separableSpaceSup_eq
-- name    : separableSpaceSup_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:52:22.284603+00:00
-- url     : https://prove2.me/theorems/bb4ee0eb-22b2-5c44-bc2b-f983bf743605
-- title:
--   separable Space Sup eq: separable Space Sup eq
-- statement:
--   The separable Space Sup eq construction uses the separable Space Sup eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SeparableSpaceSup.lean#L51-L65
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SeparableSpaceSup.lean#L51-L65

import Mathlib.Topology.Bases
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Topology.Order.Lattice
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Definitions.hex_6b.hex_52.Def_SLT_SeparableSpaceSup
set_option autoImplicit false
universe u v
open TopologicalSpace

theorem separableSpaceSup_eq {X : Type u} [TopologicalSpace X] [SeparableSpace X] [Nonempty X]
  {E : Type v} [ConditionallyCompleteLattice E] [TopologicalSpace E] [OrderClosedTopology E]
  {f : X → E} (hf : Continuous f) (hf' : BddAbove (Set.range f)) :
  ⨆ x : X, f x = ⨆ i : Nat, f (denseSeq X i) := by sorry
