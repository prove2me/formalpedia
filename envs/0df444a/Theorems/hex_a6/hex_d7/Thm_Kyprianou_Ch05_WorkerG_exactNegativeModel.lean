-- Prove2me | Theorems.hex_a6.hex_d7.Thm_Kyprianou_Ch05_WorkerG_exactNegativeModel
-- name    : Kyprianou.Ch05.WorkerG.exactNegativeModel
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T15:48:48.089506+00:00
-- url     : https://prove2.me/theorems/a6d77128-ebfc-43b3-8ff7-acef3b2209e8
-- title:
--   Exact negative model
-- statement:
--   Construct the model with its exact characteristic drift on a complete space.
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

theorem Kyprianou.Ch05.WorkerG.exactNegativeModel
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [P.IsComplete] (X : NNReal → Ω → ℝ) (hX : IsLevyProcess X P)
    (hx : ∀ t, Measurable (X t)) (T : LevyKhintchineTriple)
    (hLK : ∀ t ξ, charFun (P.map (X t)) ξ =
      Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent T ξ))
    (hNegative : T.levyMeasure (Ici 0) = 0) :
    ∃ G : Filtration NNReal (inferInstance : MeasurableSpace Ω),
      ∃ L : SpectrallyNegativeLevy P G,
        (∀ᵐ w ∂P, ∀ t, L.X t w = X t w) ∧
        L.c = T.drift ∧ L.σ = Real.sqrt (T.gaussianVariance : ℝ) ∧
        L.ν = T.levyMeasure := by sorry
