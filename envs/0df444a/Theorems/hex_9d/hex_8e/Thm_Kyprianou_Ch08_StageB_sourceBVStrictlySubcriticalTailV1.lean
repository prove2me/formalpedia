-- Prove2me | Theorems.hex_9d.hex_8e.Thm_Kyprianou_Ch08_StageB_sourceBVStrictlySubcriticalTailV1
-- name    : Kyprianou.Ch08.StageB.sourceBVStrictlySubcriticalTailV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:37:49.097577+00:00
-- url     : https://prove2.me/theorems/9d8e8bd5-6c7f-54a0-8ea0-1f18f46854ae
-- title:
--   Integrable descending jump tail with subcritical renewal mass
-- statement:
--   For a spectrally negative bounded-variation Lévy process drifting to positive infinity, its descending jump tail on the positive half-line is integrable. The physical drift is positive, and the total mass of the tail density divided by that drift is strictly less than one.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_b6.hex_d9.Def_Kyprianou_Ch08_Exercise83And810Drift_v3
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Theorems.hex_ce.hex_63.Thm_Kyprianou_Ch08_StageB_positiveSourceTripletSlopeV1
import Theorems.hex_55.hex_8a.Thm_Kyprianou_Ch08_StageB_sourceBVNormalizedTailV1

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.sourceBVStrictlySubcriticalTailV1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P)
    (hBV : HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure)
    (hup : DriftsToPositiveInfinity P D.X) :
    let d := bvDrift (-D.triplet.drift) D.triplet.levyMeasure
    let K := descendingJumpTail D.triplet.levyMeasure
    IntegrableOn K (Ioi 0) volume ∧ 0 < d ∧
      d⁻¹ * (∫ y in Ioi (0 : ℝ), K y ∂volume) < 1 := by sorry
