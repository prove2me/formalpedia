-- Prove2me | Theorems.hex_50.hex_86.Thm_FiniteLP_Rat_gap_identity
-- name    : FiniteLP.Rat.gap_identity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:27:59.856814+00:00
-- url     : https://prove2.me/theorems/5086b1e9-8f1a-5136-a33e-a77192c678cb
-- title:
--   Rat: gap identity
-- statement:
--   **(C1) Gap identity.**
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/RationalLP.lean#L64-L85
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/RationalLP.lean#L64-L85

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

theorem FiniteLP.Rat.gap_identity (p : PrimalFeasible A) (d : DualFeasible A g) :
    dualValue d - primalValue g p =
      (∑ e, d.price e * (1 - ∑ i, A i e * p.weight i)) +
      ∑ i, p.weight i * ((∑ e, A i e * d.price e) - g i) := by sorry
