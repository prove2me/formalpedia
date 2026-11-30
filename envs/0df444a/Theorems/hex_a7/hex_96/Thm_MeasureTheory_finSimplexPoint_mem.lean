-- Prove2me | Theorems.hex_a7.hex_96.Thm_MeasureTheory_finSimplexPoint_mem
-- name    : MeasureTheory.finSimplexPoint_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:13:00.736278+00:00
-- url     : https://prove2.me/theorems/a796fc6d-8e91-5442-88b4-e9ed5b04e774
-- title:
--   Measure Theory: fin Simplex Point mem
-- statement:
--   The Measure Theory construction uses the fin Simplex Point mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/SimplexFTC.lean#L36-L43
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/SimplexFTC.lean#L36-L43

module
public import Definitions.hex_88.hex_be.Def_StdSimplexMeasure_Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Definitions.hex_6c.hex_e8.Def_StdSimplexMeasure_SimplexFTC
set_option autoImplicit true
@[expose] public section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
public section
noncomputable section
open MeasureTheory

theorem MeasureTheory.finSimplexPoint_mem {v : Fin n → ℝ} (hv : v ∈ posSimplexFin n 1) :
    finSimplexPoint v ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1)) := by sorry
