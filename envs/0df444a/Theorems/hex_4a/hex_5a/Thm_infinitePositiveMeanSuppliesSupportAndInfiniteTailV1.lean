-- Prove2me | Theorems.hex_4a.hex_5a.Thm_infinitePositiveMeanSuppliesSupportAndInfiniteTailV1
-- name    : infinitePositiveMeanSuppliesSupportAndInfiniteTailV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:55:58.06655+00:00
-- url     : https://prove2.me/theorems/4a5a8998-c8b8-5fdb-94f3-37e20af308b4
-- title:
--   infinitePositiveMeanSuppliesSupportAndInfiniteTailV1
-- statement:
--   Automatically extracted helper theorem infinitePositiveMeanSuppliesSupportAndInfiniteTailV1 from oversized parent candidate 1e608730701302122be59ac614c7e443d0e63bcdc22c028dd6830d38cb24b1aa.
-- source:
--   candidate-decomposition:f2b2dae2-300c-506a-92a9-6c42ba2e962a:1e608730701302122be59ac614c7e443d0e63bcdc22c028dd6830d38cb24b1aa

import Mathlib
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem infinitePositiveMeanSuppliesSupportAndInfiniteTailV1
    (A : Measure ℝ) [IsProbabilityMeasure A]
    (hMean : (∫⁻ y, ENNReal.ofReal y ∂A) = ⊤) :
    (∃ a : ℝ, 0 < a ∧ a ∈ A.support) ∧
      (∫⁻ s in Ici (0:ℝ), A (Ioi s) ∂volume) = ⊤ := by sorry
