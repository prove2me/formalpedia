-- Prove2me | Theorems.hex_54.hex_11.Thm_Kyprianou_Ch05_WorkerG_liveRecordMassOfMarginal
-- name    : Kyprianou.Ch05.WorkerG.liveRecordMassOfMarginal
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T15:48:40.777071+00:00
-- url     : https://prove2.me/theorems/5411bc0a-2b5d-45f2-bbf4-2d1bd9d249f5
-- title:
--   Live record mass of marginal
-- statement:
--   The geometric mass of a live epoch follows from its restricted convolution-power law.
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
import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open MeasureTheory Set Filter
open Set MeasureTheory
open scoped NNReal ENNReal
open scoped ENNReal NNReal Topology
open Kyprianou.Ch05
attribute [local instance] Classical.propDecidable

theorem Kyprianou.Ch05.WorkerG.liveRecordMassOfMarginal
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (r : ENNReal) (F : Measure ℝ) [IsProbabilityMeasure F]
    (D : ℕ → Set Ω) (S : ℕ → Ω → ℝ) (hmS : ∀ n, Measurable (S n))
    (hLaw : ∀ n, (P.restrict (D n)).map (S n) = r^n • renewalConvolutionPower F n) :
    ∀ n, P (D n) = r^n := by sorry
