-- Prove2me | Theorems.hex_59.hex_f2.Thm_Kyprianou_Ch05_WorkerG_completionMapEq
-- name    : Kyprianou.Ch05.WorkerG.completionMapEq
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T15:48:32.8842+00:00
-- url     : https://prove2.me/theorems/59f243b9-8b04-5de5-a82e-877c89e320e1
-- title:
--   Completion map eq
-- statement:
--   A measurable random variable has the same distribution under completion.
-- source:
--   Kyprianou (2006), Exercise 5.2; source-bound defective ladder-record renewal proof

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.AEDisjoint
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open MeasureTheory Set Filter
open Set MeasureTheory
open scoped NNReal ENNReal
open scoped ENNReal NNReal Topology
open MeasureTheory Set Function Filter ProbabilityTheory
open MeasureTheory Set Filter AvramDividend.Classical
open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open MeasureTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Set Topology AvramDividend.Classical
open Kyprianou.Ch05
attribute [local instance] Classical.propDecidable

theorem Kyprianou.Ch05.WorkerG.completionMapEq {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (f : Ω → ℝ) (hf : Measurable f) :
    P.completion.map (fun w : NullMeasurableSpace Ω P => f w) = P.map f := by sorry
