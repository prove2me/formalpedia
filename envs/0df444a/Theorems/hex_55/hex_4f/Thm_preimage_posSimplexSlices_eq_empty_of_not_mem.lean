-- Prove2me | Theorems.hex_55.hex_4f.Thm_preimage_posSimplexSlices_eq_empty_of_not_mem
-- name    : preimage_posSimplexSlices_eq_empty_of_not_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:11.439326+00:00
-- url     : https://prove2.me/theorems/554ffddc-a817-43e4-bbcd-14c1a4544d05
-- title:
--   preimage pos Simplex Slices eq empty of not mem: preimage pos Simplex Slices eq empty of not mem
-- statement:
--   Outside `[0, r]`, every slice of `posSimplexSlices i r` is empty.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Basic.lean#L330-L341
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Basic.lean#L330-L341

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

theorem preimage_posSimplexSlices_eq_empty_of_not_mem {α : Type*} [Fintype α]
    (i : α) (r t : ℝ) (ht : t ∉ Set.Icc (0 : ℝ) r) :
    Prod.mk t ⁻¹' posSimplexSlices i r = ∅ := by sorry
