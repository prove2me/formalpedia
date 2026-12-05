-- Prove2me | Theorems.hex_94.hex_20.Thm_Kyprianou_Ch08_StageB_actualGouBVReachableUpperBoundV1
-- name    : Kyprianou.Ch08.StageB.actualGouBVReachableUpperBoundV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:48:29.04798+00:00
-- url     : https://prove2.me/theorems/94201dc5-9773-5179-811f-438bb4134630
-- title:
--   Actual bounded-variation OU process has strict upper envelope
-- statement:
--   The stated bound for the actual source process and OU transform.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_38.hex_6f.Thm_Kyprianou_Ch08_StageB_actualGOUIntegralPathwiseRepresentationV1
import Theorems.hex_c5.hex_a7.Thm_Kyprianou_Ch08_StageB_actualBVSourceIncrementBoundV1
import Theorems.hex_31.hex_50.Thm_Kyprianou_Ch08_StageB_deterministicGouBVUpperEnvelopeV1
import Theorems.hex_1b.hex_cb.Thm_Kyprianou_Ch08_StageB_gouExponentialPathCorrectionCadlagV1
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.actualGouBVReachableUpperBoundV1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (M : GOUInput Ω P) (y : ℝ)
    (hBV : HasBoundedVariationTriplet M.driver.gaussianCoefficient M.driver.triplet.levyMeasure)
    (hy : M.meanReversion*y < bvDrift (-M.driver.triplet.drift) M.driver.triplet.levyMeasure) :
    ∀ᵐ w ∂P, ∀ t : ℝ≥0, GOUPath M y t w <
      bvDrift (-M.driver.triplet.drift) M.driver.triplet.levyMeasure / M.meanReversion := by sorry
