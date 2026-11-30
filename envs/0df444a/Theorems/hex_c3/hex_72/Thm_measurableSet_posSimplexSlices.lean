-- Prove2me | Theorems.hex_c3.hex_72.Thm_measurableSet_posSimplexSlices
-- name    : measurableSet_posSimplexSlices
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:59.518499+00:00
-- url     : https://prove2.me/theorems/c372a612-23d8-462a-94d8-dc6d9b4d49ce
-- title:
--   measurable Set pos Simplex Slices: measurable Set pos Simplex Slices
-- statement:
--   The product-coordinate presentation of a positive simplex is measurable.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Basic.lean#L309-L313
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Basic.lean#L309-L313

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

theorem measurableSet_posSimplexSlices {α : Type*} [Fintype α] (i : α) (r : ℝ) :
    MeasurableSet (posSimplexSlices i r) := by sorry
