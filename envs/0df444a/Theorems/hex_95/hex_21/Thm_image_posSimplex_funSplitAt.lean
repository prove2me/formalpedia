-- Prove2me | Theorems.hex_95.hex_21.Thm_image_posSimplex_funSplitAt
-- name    : image_posSimplex_funSplitAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:27.228207+00:00
-- url     : https://prove2.me/theorems/9521a29a-434b-561e-92d1-33a092753b1e
-- title:
--   image pos Simplex fun Split At: image pos Simplex fun Split At
-- statement:
--   Separating one coordinate identifies a positive simplex with its product-coordinate
--   presentation.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Basic.lean#L279-L306
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Basic.lean#L279-L306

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

theorem image_posSimplex_funSplitAt {α : Type*} [Fintype α] (i : α) (r : ℝ) :
    Homeomorph.funSplitAt ℝ i '' posSimplex α r = posSimplexSlices i r := by sorry
