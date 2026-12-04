-- Prove2me | Theorems.hex_c9.hex_43.Thm_boundedEventuallyRenewalHarmonicProfileVanishesAtInfiniteMeanV1
-- name    : boundedEventuallyRenewalHarmonicProfileVanishesAtInfiniteMeanV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:55:58.19716+00:00
-- url     : https://prove2.me/theorems/c94353ad-d8ad-5cd3-916c-c6141231a0d5
-- title:
--   boundedEventuallyRenewalHarmonicProfileVanishesAtInfiniteMeanV1
-- statement:
--   Automatically extracted helper theorem boundedEventuallyRenewalHarmonicProfileVanishesAtInfiniteMeanV1 from oversized parent candidate 1e608730701302122be59ac614c7e443d0e63bcdc22c028dd6830d38cb24b1aa.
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

theorem boundedEventuallyRenewalHarmonicProfileVanishesAtInfiniteMeanV1
    (A : Measure ℝ) [IsProbabilityMeasure A] (a : ℝ) (ha : 0 < a) (haS : a ∈ A.support)
    (T : ℝ → ENNReal) (hT : Antitone T) (htop : T 0 ≠ ⊤)
    (hInf : (∫⁻ s in Ici (0:ℝ), T s ∂volume) = ⊤)
    (Z : ℝ → ℝ) (hUC : UniformContinuous Z) (hB : ∀ t, 0 ≤ Z t ∧ Z t ≤ 1)
    (hHarm : ∀ᶠ x in atTop, Z x = ∫ y, Z (x-y) ∂A)
    (K : ENNReal) (hK : K ≠ ⊤)
    (hTest : ∀ x, (∫⁻ s in Ici (0:ℝ), T s * ENNReal.ofReal (Z (x-s)) ∂volume) ≤ K) :
    Tendsto Z atTop (𝓝 0) := by sorry
