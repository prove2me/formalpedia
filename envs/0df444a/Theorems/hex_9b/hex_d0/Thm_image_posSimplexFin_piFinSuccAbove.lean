-- Prove2me | Theorems.hex_9b.hex_d0.Thm_image_posSimplexFin_piFinSuccAbove
-- name    : image_posSimplexFin_piFinSuccAbove
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:44.071248+00:00
-- url     : https://prove2.me/theorems/9bd05a08-f4dd-496f-925a-b4bd3bf6f186
-- title:
--   image pos Simplex Fin pi Fin Succ Above: image pos Simplex Fin pi Fin Succ Above
-- statement:
--   Separating the zeroth coordinate maps a positive `(n + 1)`-simplex to its
--   product-coordinate presentation.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Basic.lean#L73-L104
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Basic.lean#L73-L104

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

theorem image_posSimplexFin_piFinSuccAbove (n : ℕ) (r : ℝ) :
    let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    e '' posSimplexFin (n + 1) r = posSimplexFinSuccSlices n r := by sorry
