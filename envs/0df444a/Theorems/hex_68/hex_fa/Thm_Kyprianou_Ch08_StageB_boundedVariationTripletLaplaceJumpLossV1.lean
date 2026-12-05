-- Prove2me | Theorems.hex_68.hex_fa.Thm_Kyprianou_Ch08_StageB_boundedVariationTripletLaplaceJumpLossV1
-- name    : Kyprianou.Ch08.StageB.boundedVariationTripletLaplaceJumpLossV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:46:28.754458+00:00
-- url     : https://prove2.me/theorems/68fa246e-e325-56eb-b1c5-36ab9f79cca0
-- title:
--   Bounded Variation Triplet Laplace Jump Loss
-- statement:
--   The stated exact supporting identity for competing spectrally negative Lévy components.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology MeasurableSpace Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.boundedVariationTripletLaplaceJumpLossV1 (a : ℝ) (ν : Measure ℝ) (hν : ProbabilityTheory.IsLevyMeasure ν)
    (hneg : ν (Ici (0 : ℝ)) = 0) (hBV : HasBoundedVariationTriplet 0 ν)
    (b : ℝ) (hb : 0 < b) :
    let G := fun z : ℝ => (1 - Real.exp (b*z))/b
    Integrable G ν ∧ 0 ≤ᵐ[ν] G ∧
      tripletLaplace a 0 ν b / b = bvDrift a ν - (∫ z, G z ∂ν) := by sorry
