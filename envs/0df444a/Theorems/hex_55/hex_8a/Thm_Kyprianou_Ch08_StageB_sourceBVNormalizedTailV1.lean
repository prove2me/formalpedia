-- Prove2me | Theorems.hex_55.hex_8a.Thm_Kyprianou_Ch08_StageB_sourceBVNormalizedTailV1
-- name    : Kyprianou.Ch08.StageB.sourceBVNormalizedTailV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:33:13.04378+00:00
-- url     : https://prove2.me/theorems/558aa77a-064d-58e7-9a43-5e81692f6191
-- title:
--   Bounded-variation normalized Laplace exponent and discounted negative jump tail
-- statement:
--   For a Chapter 8 bounded-variation source, the negative jump tail is integrable under every strictly positive exponential discount. At each such parameter, the Laplace exponent divided by the parameter is the physical drift minus that discounted tail integral.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Theorems.hex_de.hex_8e.Thm_Kyprianou_Ch04_negativeTailLaplaceLayercake
import Theorems.hex_79.hex_47.Thm_Kyprianou_Ch08_StageB_p2m86_bv_compensated_integral_exact_partition

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.sourceBVNormalizedTailV1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P)
    (hBV : HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure)
    (β : ℝ) (hβ : 0 < β) :
    let d := bvDrift (-D.triplet.drift) D.triplet.levyMeasure
    let K := descendingJumpTail D.triplet.levyMeasure
    IntegrableOn (fun y => Real.exp (-(β * y)) * K y) (Ioi 0) ∧
    tripletLaplace (-D.triplet.drift) D.gaussianCoefficient D.triplet.levyMeasure β / β =
      d - ∫ y in Ioi (0 : ℝ), Real.exp (-(β * y)) * K y := by sorry
