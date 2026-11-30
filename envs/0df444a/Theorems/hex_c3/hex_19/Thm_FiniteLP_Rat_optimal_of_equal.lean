-- Prove2me | Theorems.hex_c3.hex_19.Thm_FiniteLP_Rat_optimal_of_equal
-- name    : FiniteLP.Rat.optimal_of_equal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:53:10.058652+00:00
-- url     : https://prove2.me/theorems/c3192242-070f-5bee-9fdd-4d8ba55d9490
-- title:
--   Rat: optimal of equal
-- statement:
--   A primal/dual pair of equal value is optimal on both sides.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/RationalLP.lean#L132-L138
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/RationalLP.lean#L132-L138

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

theorem FiniteLP.Rat.optimal_of_equal (p : PrimalFeasible A) (d : DualFeasible A g)
    (heq : primalValue g p = dualValue d) :
    (∀ p' : PrimalFeasible A, primalValue g p' ≤ primalValue g p) ∧
    (∀ d' : DualFeasible A g, dualValue d ≤ dualValue d') := by sorry
