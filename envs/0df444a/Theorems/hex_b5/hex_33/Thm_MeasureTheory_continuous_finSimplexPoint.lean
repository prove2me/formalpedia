-- Prove2me | Theorems.hex_b5.hex_33.Thm_MeasureTheory_continuous_finSimplexPoint
-- name    : MeasureTheory.continuous_finSimplexPoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:29.10991+00:00
-- url     : https://prove2.me/theorems/b5332bad-faf3-5e93-afd3-04e26298816b
-- title:
--   Measure Theory: continuous fin Simplex Point
-- statement:
--   The Measure Theory construction uses the continuous fin Simplex Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/SimplexFTC.lean#L32-L34
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/SimplexFTC.lean#L32-L34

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

theorem MeasureTheory.continuous_finSimplexPoint : Continuous (finSimplexPoint (n := n)) := by sorry
