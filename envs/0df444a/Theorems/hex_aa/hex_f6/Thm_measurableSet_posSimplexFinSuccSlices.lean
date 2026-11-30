-- Prove2me | Theorems.hex_aa.hex_f6.Thm_measurableSet_posSimplexFinSuccSlices
-- name    : measurableSet_posSimplexFinSuccSlices
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:37.460603+00:00
-- url     : https://prove2.me/theorems/aaf6ede8-8aee-5ff8-9c95-faf6d3391cbd
-- title:
--   measurable Set pos Simplex Fin Succ Slices: measurable Set pos Simplex Fin Succ Slices
-- statement:
--   The product-coordinate presentation of a positive simplex is measurable.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Basic.lean#L54-L69
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Basic.lean#L54-L69

module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
public import Definitions.hex_e4.hex_98.Def_StdSimplexMeasure_PositiveSimplex_Basic
set_option autoImplicit true
@[expose] public section
open MeasureTheory
open scoped Classical
public section
noncomputable section

theorem measurableSet_posSimplexFinSuccSlices (n : ℕ) (r : ℝ) :
    MeasurableSet (posSimplexFinSuccSlices n r) := by sorry
