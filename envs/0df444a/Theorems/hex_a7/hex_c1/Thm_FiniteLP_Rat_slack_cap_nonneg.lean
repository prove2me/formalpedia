-- Prove2me | Theorems.hex_a7.hex_c1.Thm_FiniteLP_Rat_slack_cap_nonneg
-- name    : FiniteLP.Rat.slack_cap_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:42:29.576213+00:00
-- url     : https://prove2.me/theorems/a7c1c46b-0cc7-45a8-b40d-0cc827d1b6d4
-- title:
--   Rat: slack cap nonneg
-- statement:
--   The Rat construction uses the slack cap nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/RationalLP.lean#L87-L89
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/RationalLP.lean#L87-L89

module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Set
public import Definitions.hex_26.hex_4c.Def_ErdosPaperI_RationalLP
set_option autoImplicit true
@[expose] public section
public section
open Finset
open FiniteLP FiniteLP.Rat
variable {I E : Type*} [Fintype I] [Fintype E]
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {A : I → E → K} {g : I → K}

theorem FiniteLP.Rat.slack_cap_nonneg (p : PrimalFeasible A) (d : DualFeasible A g) (e : E) :
    0 ≤ d.price e * (1 - ∑ i, A i e * p.weight i) := by sorry
