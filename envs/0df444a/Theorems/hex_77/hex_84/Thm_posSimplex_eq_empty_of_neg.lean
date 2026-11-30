-- Prove2me | Theorems.hex_77.hex_84.Thm_posSimplex_eq_empty_of_neg
-- name    : posSimplex_eq_empty_of_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:09:41.558274+00:00
-- url     : https://prove2.me/theorems/7784e12d-2014-5c94-b9fa-f063c3b15b03
-- title:
--   pos Simplex eq empty of neg: pos Simplex eq empty of neg
-- statement:
--   A positive simplex of negative radius is empty.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Basic.lean#L254-L262
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Basic.lean#L254-L262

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

theorem posSimplex_eq_empty_of_neg {α : Type*} [Fintype α] {r : ℝ} (hr : r < 0) :
    posSimplex α r = ∅ := by sorry
