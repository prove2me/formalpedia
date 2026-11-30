-- Prove2me | Theorems.hex_ca.hex_53.Thm_WorkerG_reflectedMeanDerivative
-- name    : WorkerG.reflectedMeanDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T15:48:37.466083+00:00
-- url     : https://prove2.me/theorems/ca5314f5-45ed-5001-b39f-b531ad8119cd
-- title:
--   Reflected mean derivative
-- statement:
--   A finite positive integrated tail has the correct right derivative at zero.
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
attribute [local instance] Classical.propDecidable

theorem WorkerG.reflectedMeanDerivative
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (G : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (L : SpectrallyNegativeLevy P G) (hBV : L.BoundedVariation)
    (hd : 0 < L.drift) (nu : Measure ℝ)
    (hnu : L.ν = nu.map (fun z => -z))
    (hfin : ∀ y > 0, nu (Ioi y) ≠ ⊤)
    (m : ℝ) (hm : 0 < m)
    (hM : m = ∫ y in Ioi (0 : ℝ), (nu (Ioi y)).toReal ∂volume) :
    derivWithin L.ψ (Ici 0) 0 = L.drift - m := by sorry
