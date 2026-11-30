-- Prove2me | Theorems.hex_57.hex_2a.Thm_Kyprianou_Ch05_WorkerG_reflectedProcessLK
-- name    : Kyprianou.Ch05.WorkerG.reflectedProcessLK
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T16:00:56.255098+00:00
-- url     : https://prove2.me/theorems/572a6086-b6b0-5ab0-96ea-06e1db9b417e
-- title:
--   Reflected process lk
-- statement:
--   The negated process has the reflected characteristic triplet.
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
import Theorems.hex_e4.hex_70.Thm_Kyprianou_Ch05_WorkerG_reflectLevyMeasure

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
open Kyprianou.Ch05

theorem Kyprianou.Ch05.WorkerG.reflectedProcessLK
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : NNReal → Ω → ℝ) (hY : IsLevyProcess Y P)
    (T : LevyKhintchineTriple)
    (hLK : ∀ (t : NNReal) (xi : ℝ), charFun (P.map (Y t)) xi =
      Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent T xi)) :
    let U : LevyKhintchineTriple :=
      ⟨-T.drift,T.gaussianVariance,T.levyMeasure.map (fun z => -z),
        Kyprianou.Ch05.WorkerG.reflectLevyMeasure T.levyMeasure T.levyMeasure_isLevyMeasure⟩
    ∀ t ξ, charFun (P.map (fun w => -Y t w)) ξ =
      Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent U ξ) := by sorry
