-- Prove2me | Theorems.hex_76.hex_3e.Thm_Kyprianou_Ch09_sourceZeroScaleSurvivalShapeV1
-- name    : Kyprianou.Ch09.sourceZeroScaleSurvivalShapeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:38:53.902665+00:00
-- url     : https://prove2.me/theorems/763ecaa7-dd61-5e8c-943d-d72e763dff56
-- title:
--   Strict future rise of the actual zero-scale function
-- statement:
--   For an actual spectrally negative model with positive drift, finite path infimum and nontrivial negative tails at every reserve, the zero-scale function is nondecreasing and eventually rises beyond each positive reserve.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_11.hex_25.Thm_Kyprianou_Ch08_StageB_sourceSurvivalScaleFromPositiveDriftV1
import Theorems.hex_d0.hex_3d.Thm_Kyprianou_Ch08_StageB_neverNegative_iff_densePositiveV1
import Theorems.hex_81.hex_7b.Thm_Kyprianou_Ch09_scaleRiseFromSurvivalV1
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch09.sourceZeroScaleSurvivalShapeV1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (V : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hV : HasSourceScaleFamily ψ V) (hDrift : DriftsToPositiveInfinity P D.X)
    (hm : ∀ t, AEMeasurable (D.X t) P)
    (hr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => D.X s w) (Ici t) t)
    (hLower : ∀ᵐ w ∂P, ∃ b : ℝ, ∀ t : ℝ≥0, b ≤ D.X t w)
    (hNeg : ∀ a < 0, ∃ t : ℝ≥0, 0 < t ∧ 0 < P {w | D.X t w < a}) :
    MonotoneOn (V 0) (Ici 0) ∧ ∀ x > 0, ∃ y, x < y ∧ V 0 x < V 0 y := by sorry
