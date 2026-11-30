-- Prove2me | Theorems.hex_c1.hex_f6.Thm_volume_posSimplex_toReal
-- name    : volume_posSimplex_toReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:09:42.032794+00:00
-- url     : https://prove2.me/theorems/c1f6c504-d407-4522-a264-50d5b1d88ceb
-- title:
--   volume pos Simplex to Real: volume pos Simplex to Real
-- statement:
--   Real-valued form of the positive-simplex volume formula.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Basic.lean#L400-L404
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Basic.lean#L400-L404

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

theorem volume_posSimplex_toReal (α : Type*) [Fintype α] (r : ℝ) (hr : 0 ≤ r) :
    (volume (posSimplex α r)).toReal =
      r ^ Fintype.card α / Nat.factorial (Fintype.card α) := by sorry
