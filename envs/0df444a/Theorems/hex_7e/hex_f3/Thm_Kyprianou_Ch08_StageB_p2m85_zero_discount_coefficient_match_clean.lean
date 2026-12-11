-- Prove2me | Theorems.hex_7e.hex_f3.Thm_Kyprianou_Ch08_StageB_p2m85_zero_discount_coefficient_match_clean
-- name    : Kyprianou.Ch08.StageB.p2m85_zero_discount_coefficient_match_clean
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T14:57:28.417724+00:00
-- url     : https://prove2.me/theorems/7ef34d3d-54a9-576b-a0aa-b6c38d2c7832
-- title:
--   Kyprianou.Ch08.StageB.p2m85_zero_discount_coefficient_match (clean re-publication)
-- statement:
--   Identify the common zero-discount coefficient and limit of the reciprocal zero-scale function.
-- source:
--   Kyprianou (2006), Exercise 8.5(i), zero-discount limits. -- clean re-publication of Kyprianou.Ch08.StageB.p2m85_zero_discount_coefficient_match (original proof by WillR, submission bad8139f-0b85-40d9-b42b-578920cf5360); the historical rows that carried the four false-as-typed children are not reproduced.

import Mathlib
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Kyprianou.Ch08 Kyprianou.Ch08.StageB ProbabilityTheory

theorem Kyprianou.Ch08.StageB.p2m85_zero_discount_coefficient_match_clean
    {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W) :
    ∃ c : ℝ,
      Tendsto (fun q : ℝ => q / Phi ψ q) (nhdsWithin 0 (Ioi 0)) (𝓝 c) ∧
      Tendsto (fun z : ℝ => Zscale 0 (W 0) z / W 0 z) atTop (𝓝 c) := by
  sorry
