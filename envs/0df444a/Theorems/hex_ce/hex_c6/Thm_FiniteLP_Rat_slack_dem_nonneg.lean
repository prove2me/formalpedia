-- Prove2me | Theorems.hex_ce.hex_c6.Thm_FiniteLP_Rat_slack_dem_nonneg
-- name    : FiniteLP.Rat.slack_dem_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:28:10.665715+00:00
-- url     : https://prove2.me/theorems/cec68cbe-fa5a-42d9-b9a8-60e7cb8f7e5e
-- title:
--   Rat: slack dem nonneg
-- statement:
--   The Rat construction uses the slack dem nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/RationalLP.lean#L91-L93
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/RationalLP.lean#L91-L93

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

theorem FiniteLP.Rat.slack_dem_nonneg (p : PrimalFeasible A) (d : DualFeasible A g) (i : I) :
    0 ≤ p.weight i * ((∑ e, A i e * d.price e) - g i) := by sorry
