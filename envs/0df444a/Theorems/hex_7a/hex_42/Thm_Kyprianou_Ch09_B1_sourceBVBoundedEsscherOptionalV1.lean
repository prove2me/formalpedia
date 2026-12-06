-- Prove2me | Theorems.hex_7a.hex_42.Thm_Kyprianou_Ch09_B1_sourceBVBoundedEsscherOptionalV1
-- name    : Kyprianou.Ch09.B1.sourceBVBoundedEsscherOptionalV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:37:59.512413+00:00
-- url     : https://prove2.me/theorems/7a42dcbf-4e9d-5f41-bd5e-e6e659f2da42
-- title:
--   Bounded optional sampling of the actual spectrally negative Esscher density
-- statement:
--   For an actual bounded-variation spectrally negative source with cumulant q at β≥0, the stopped Esscher density at any bounded stopping time is integrable with expectation one.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_35.hex_f6.Thm_Kyprianou_Ch09_B1_sourceBVExponentSlopeAtInfinityV2
import Theorems.hex_30.hex_e3.Thm_Kyprianou_Ch09_B1_sourceNotAntitoneOfPositiveExponentSlopeV1
import Theorems.hex_9a.hex_8f.Thm_Kyprianou_Ch09_bvSourceModelToChapterEightV1
import Theorems.hex_7b.hex_a9.Thm_Kyprianou_Ch03_esscherDensityMartingaleRightContinuousV1
import Theorems.hex_ec.hex_36.Thm_Kyprianou_Ch09_boundedMartingaleOptionalWithLocalEnvelopeV1

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Topology
open Kyprianou.Ch08 Kyprianou.Ch09 Kyprianou.Ch09.B1
set_option autoImplicit false

theorem Kyprianou.Ch09.B1.sourceBVBoundedEsscherOptionalV1 {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ)
    (S : ℝ≥0 → Ω → ℝ) (J : Measure ℝ) (hX : SourceModel P X F)
    (hBV : IsBVNegativeLevy P X ψ d S J) (β q : ℝ) (hβ : 0 ≤ β) (hq : 0 ≤ q)
    (hψ : ψ β = q) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0)))
    (T : ℝ≥0) (hT : ∀ w, τ w ≤ T) :
    Integrable (fun w => Real.exp (β * X (τ w) w - q * (τ w : ℝ))) P ∧
    (∫ w, Real.exp (β * X (τ w) w - q * (τ w : ℝ)) ∂P) = 1 := by sorry
