-- Prove2me | Theorems.hex_86.hex_79.Thm_measurableSet_posSimplexFin
-- name    : measurableSet_posSimplexFin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:25.027053+00:00
-- url     : https://prove2.me/theorems/8679e3ec-4a47-46fa-89f8-a9455a226968
-- title:
--   measurable Set pos Simplex Fin: measurable Set pos Simplex Fin
-- statement:
--   The finite-coordinate positive simplex is measurable.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Basic.lean#L31-L39
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Basic.lean#L31-L39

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

theorem measurableSet_posSimplexFin (n : ℕ) (r : ℝ) :
    MeasurableSet (posSimplexFin n r) := by sorry
