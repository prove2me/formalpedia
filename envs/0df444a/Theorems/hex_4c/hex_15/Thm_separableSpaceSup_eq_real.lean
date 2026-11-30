-- Prove2me | Theorems.hex_4c.hex_15.Thm_separableSpaceSup_eq_real
-- name    : separableSpaceSup_eq_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:56:09.364943+00:00
-- url     : https://prove2.me/theorems/4c15067b-1163-507c-87f9-795d682e422e
-- title:
--   separable Space Sup eq real: separable Space Sup eq real
-- statement:
--   The separable Space Sup eq real construction uses the separable Space Sup eq real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SeparableSpaceSup.lean#L67-L80
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SeparableSpaceSup.lean#L67-L80

import Mathlib.Topology.Bases
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Topology.Order.Lattice
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Definitions.hex_6b.hex_52.Def_SLT_SeparableSpaceSup
set_option autoImplicit false
universe u v
open TopologicalSpace

theorem separableSpaceSup_eq_real {X : Type u} [TopologicalSpace X] [SeparableSpace X] [Nonempty X]
  {f : X → ℝ} (hf : Continuous f) :
  ⨆ x : X, f x = ⨆ i : Nat, f (denseSeq X i) := by sorry
