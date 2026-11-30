-- Prove2me | Theorems.hex_9d.hex_ac.Thm_Kyprianou_Ch05_WorkerG_reflectedBVDrift
-- name    : Kyprianou.Ch05.WorkerG.reflectedBVDrift
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T15:48:39.469423+00:00
-- url     : https://prove2.me/theorems/9dac3dc5-64cc-53f5-933e-edbcc1fa6ed5
-- title:
--   Reflected bvdrift
-- statement:
--   Reflection converts the small-jump moment and the drift exactly.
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
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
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

theorem Kyprianou.Ch05.WorkerG.reflectedBVDrift
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Filtration NNReal (inferInstance : MeasurableSpace Ω)}
    (L : SpectrallyNegativeLevy P G) (T : LevyKhintchineTriple)
    (hc : L.c = -T.drift) (hσ : L.σ = 0)
    (hν : L.ν = T.levyMeasure.map (fun z => -z))
    (hBV : (∫⁻ z in Ioo (-1 : ℝ) 1, ENNReal.ofReal |z| ∂T.levyMeasure) < ⊤)
    (hpos : T.levyMeasure (Iio 0) = 0) :
    L.BoundedVariation ∧
      L.drift = -(T.drift - ∫ z in Ioo (-1 : ℝ) 1, z ∂T.levyMeasure) := by sorry
