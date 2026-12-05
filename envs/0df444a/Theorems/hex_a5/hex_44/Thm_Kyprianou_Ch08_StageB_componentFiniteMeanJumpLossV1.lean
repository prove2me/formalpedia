-- Prove2me | Theorems.hex_a5.hex_44.Thm_Kyprianou_Ch08_StageB_componentFiniteMeanJumpLossV1
-- name    : Kyprianou.Ch08.StageB.componentFiniteMeanJumpLossV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:49:23.750036+00:00
-- url     : https://prove2.me/theorems/a5445a2e-8ead-5c44-bb89-51677f7903ac
-- title:
--   Component Finite Mean Jump Loss
-- statement:
--   The stated exact supporting identity for competing spectrally negative Lévy components.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_fa.Def_Kyprianou_Ch08_Exercise87And89AndGOUDrift_v3
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_bf.hex_c0.Thm_Kyprianou_Ch08_StageB_boundedVariationFiniteMeanJumpLossV1
import Theorems.hex_c7.hex_f5.Thm_Kyprianou_Ch08_StageB_componentPositiveMomentFromTripletV1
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

theorem Kyprianou.Ch08.StageB.componentFiniteMeanJumpLossV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (n : ℕ) (C : CompetingRiskPathData Ω n)
    (triples : Fin n → ProbabilityTheory.LevyKhintchineTriple) (i : Fin n)
    (hC : HasIndependentCompetingLevyComponents P n C D triples)
    (hBV : HasBoundedVariationTriplet ((triples i).gaussianVariance : ℝ)
      (triples i).levyMeasure)
    (hX : Integrable (C.component i 1) P) :
    (∫⁻ z, ENNReal.ofReal (-z) ∂(triples i).levyMeasure).toReal =
      bvDrift (-(triples i).drift) (triples i).levyMeasure - ∫ w, C.component i 1 w ∂P := by sorry
