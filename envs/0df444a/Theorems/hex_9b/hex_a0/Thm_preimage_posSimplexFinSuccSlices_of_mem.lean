-- Prove2me | Theorems.hex_9b.hex_a0.Thm_preimage_posSimplexFinSuccSlices_of_mem
-- name    : preimage_posSimplexFinSuccSlices_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:58.092984+00:00
-- url     : https://prove2.me/theorems/9ba09772-bf81-4edf-bb9b-9418755d7826
-- title:
--   preimage pos Simplex Fin Succ Slices of mem: preimage pos Simplex Fin Succ Slices of mem
-- statement:
--   A slice of the product-coordinate presentation at `t ∈ [0, r]` is the positive simplex
--   of radius `r - t`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Basic.lean#L108-L117
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Basic.lean#L108-L117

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

theorem preimage_posSimplexFinSuccSlices_of_mem (n : ℕ) (r t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) r) :
    Prod.mk t ⁻¹' posSimplexFinSuccSlices n r = posSimplexFin n (r - t) := by sorry
