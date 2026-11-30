-- Prove2me | Theorems.hex_77.hex_98.Thm_preimage_posSimplexFinSuccSlices_eq_empty_of_not_mem
-- name    : preimage_posSimplexFinSuccSlices_eq_empty_of_not_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:51.760181+00:00
-- url     : https://prove2.me/theorems/779857ea-d8f8-518d-a195-cf8aa8e4264a
-- title:
--   preimage pos Simplex Fin Succ Slices eq empty of not mem: preimage pos Simplex Fin Succ Slices eq empty of not mem
-- statement:
--   Outside `[0, r]`, the slices in the product-coordinate presentation are empty.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Basic.lean#L120-L130
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Basic.lean#L120-L130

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

theorem preimage_posSimplexFinSuccSlices_eq_empty_of_not_mem
    (n : ℕ) (r t : ℝ) (ht : t ∉ Set.Icc (0 : ℝ) r) :
    Prod.mk t ⁻¹' posSimplexFinSuccSlices n r = ∅ := by sorry
