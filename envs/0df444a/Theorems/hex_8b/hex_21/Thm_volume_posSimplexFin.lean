-- Prove2me | Theorems.hex_8b.hex_21.Thm_volume_posSimplexFin
-- name    : volume_posSimplexFin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:03:05.043188+00:00
-- url     : https://prove2.me/theorems/8b214871-fd15-5dd1-80ca-d03d3abe0fe3
-- title:
--   volume pos Simplex Fin: volume pos Simplex Fin
-- statement:
--   The `n`-dimensional volume of the positive simplex of radius `r` is `r ^ n / n!`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Basic.lean#L232-L239
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Basic.lean#L232-L239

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

theorem volume_posSimplexFin (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    volume (posSimplexFin n r) = ENNReal.ofReal r ^ n / Nat.factorial n := by sorry
