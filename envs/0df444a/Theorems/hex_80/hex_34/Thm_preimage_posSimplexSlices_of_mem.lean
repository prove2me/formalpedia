-- Prove2me | Theorems.hex_80.hex_34.Thm_preimage_posSimplexSlices_of_mem
-- name    : preimage_posSimplexSlices_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:57.912839+00:00
-- url     : https://prove2.me/theorems/803412f3-a223-5f4f-864e-9a1e4f82d47c
-- title:
--   preimage pos Simplex Slices of mem: preimage pos Simplex Slices of mem
-- statement:
--   A slice of `posSimplexSlices i r` at a point of `[0, r]` is the positive simplex of
--   radius `r - t` in the remaining coordinates.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Basic.lean#L317-L327
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Basic.lean#L317-L327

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

theorem preimage_posSimplexSlices_of_mem {α : Type*} [Fintype α]
    (i : α) (r t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) r) :
    Prod.mk t ⁻¹' posSimplexSlices i r = posSimplex {j : α // j ≠ i} (r - t) := by sorry
