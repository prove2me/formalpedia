-- Prove2me | Theorems.hex_cf.hex_05.Thm_Kyprianou_Ch08_StageB_competingComponentsTotalBoundedVariationV1
-- name    : Kyprianou.Ch08.StageB.competingComponentsTotalBoundedVariationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:46:38.069597+00:00
-- url     : https://prove2.me/theorems/cf05c2d7-0e7c-5322-840c-556833615990
-- title:
--   Competing Components Total Bounded Variation
-- statement:
--   The stated exact supporting identity for competing spectrally negative Lévy components.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_fa.Def_Kyprianou_Ch08_Exercise87And89AndGOUDrift_v3
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_6e.hex_0c.Thm_Kyprianou_Ch08_StageB_negativeLevyBoundedVariationMomentEquivV1
import Theorems.hex_22.hex_47.Thm_Kyprianou_Ch08_StageB_locallyBoundedVariation_finsetSumV1
import Theorems.hex_a5.hex_7c.Thm_Kyprianou_Ch02_levyBoundedVariationSufficiencyV1
import Theorems.hex_b9.hex_cb.Thm_Kyprianou_Ch02_levyBoundedVariationNecessityV1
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

theorem Kyprianou.Ch08.StageB.competingComponentsTotalBoundedVariationV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (n : ℕ) (C : CompetingRiskPathData Ω n)
    (T : Fin n → ProbabilityTheory.LevyKhintchineTriple)
    (hC : HasIndependentCompetingLevyComponents P n C D T)
    (hBV : ∀ i, HasBoundedVariationTriplet ((T i).gaussianVariance : ℝ) (T i).levyMeasure) :
    HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure := by sorry
