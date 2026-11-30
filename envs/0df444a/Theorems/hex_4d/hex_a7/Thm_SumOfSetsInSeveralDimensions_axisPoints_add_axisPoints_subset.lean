-- Prove2me | Theorems.hex_4d.hex_a7.Thm_SumOfSetsInSeveralDimensions_axisPoints_add_axisPoints_subset
-- name    : SumOfSetsInSeveralDimensions.axisPoints_add_axisPoints_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T04:07:55.076534+00:00
-- url     : https://prove2.me/theorems/4da78765-ac0b-5972-810c-10c2af36966d
-- title:
--   Sum Of Sets In Several Dimensions: axis Points add axis Points subset
-- statement:
--   The Sum Of Sets In Several Dimensions construction uses the axis Points add axis Points subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/SumOfSetsInSeveralDimensions/blob/1f8da867debcce675e07cac515ea9598c1245a92/SumOfSetsInSeveralDimensions/Construction.lean#L100-L107
-- source:
--   https://github.com/gdahia/SumOfSetsInSeveralDimensions/blob/1f8da867debcce675e07cac515ea9598c1245a92/SumOfSetsInSeveralDimensions/Construction.lean#L100-L107

module
public import Definitions.hex_a8.hex_5a.Def_SumOfSetsInSeveralDimensions_AffineDim
public import Definitions.hex_6f.hex_6a.Def_SumOfSetsInSeveralDimensions_LowerBoundFunction
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Fintype.Fin
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic.Linarith
public import Definitions.hex_40.hex_31.Def_SumOfSetsInSeveralDimensions_AffineDimSumset
public import Definitions.hex_11.hex_d2.Def_SumOfSetsInSeveralDimensions_LowerBound
public import Definitions.hex_1a.hex_b2.Def_SumOfSetsInSeveralDimensions_LowerBoundValues
public import Definitions.hex_6d.hex_a3.Def_SumOfSetsInSeveralDimensions_Construction
set_option autoImplicit true
@[expose] public section
public section
open SumOfSetsInSeveralDimensions
open Finset
open scoped Pointwise
variable {e : ℕ}

theorem SumOfSetsInSeveralDimensions.axisPoints_add_axisPoints_subset (k l : ℕ) :
    axisPoints e k + axisPoints e l ⊆ axisPoints e (k + l) := by sorry
