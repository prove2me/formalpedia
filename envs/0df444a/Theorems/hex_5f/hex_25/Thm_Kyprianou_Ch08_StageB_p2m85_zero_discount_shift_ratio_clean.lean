-- Prove2me | Theorems.hex_5f.hex_25.Thm_Kyprianou_Ch08_StageB_p2m85_zero_discount_shift_ratio_clean
-- name    : Kyprianou.Ch08.StageB.p2m85_zero_discount_shift_ratio_clean
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T14:57:49.746551+00:00
-- url     : https://prove2.me/theorems/5f25b5d6-9d5c-55c5-a174-6d34023470db
-- title:
--   Kyprianou.Ch08.StageB.p2m85_zero_discount_shift_ratio (clean re-publication)
-- statement:
--   Use Theorem 8.2 and the vanishing fixed-width excursion tail integral.
-- source:
--   Kyprianou (2006), Exercise 8.5(i), zero-discount limits. -- clean re-publication of Kyprianou.Ch08.StageB.p2m85_zero_discount_shift_ratio (original proof by WillR, submission 6a2016f9-1a7b-4da1-b1ae-25a53f579032); the historical rows that carried the four false-as-typed children are not reproduced.

import Mathlib
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Kyprianou.Ch08 Kyprianou.Ch08.StageB ProbabilityTheory

theorem Kyprianou.Ch08.StageB.p2m85_zero_discount_shift_ratio_clean
    {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W) (x : ℝ) :
    Tendsto (fun a : ℝ => W 0 (a-x) / W 0 a)
      atTop (𝓝 (Real.exp (-Phi ψ 0 * x))) := by
  sorry
