-- Prove2me | Theorems.hex_c9.hex_a3.Thm_triangularRenewalSmoothingProvidesBoundedTailAndHarmonicProfilesV1
-- name    : triangularRenewalSmoothingProvidesBoundedTailAndHarmonicProfilesV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:55:57.987267+00:00
-- url     : https://prove2.me/theorems/c9a3eb04-5bd0-5d50-93b9-0f1921f89603
-- title:
--   triangularRenewalSmoothingProvidesBoundedTailAndHarmonicProfilesV1
-- statement:
--   Automatically extracted helper theorem triangularRenewalSmoothingProvidesBoundedTailAndHarmonicProfilesV1 from oversized parent candidate 1e608730701302122be59ac614c7e443d0e63bcdc22c028dd6830d38cb24b1aa.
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

theorem triangularRenewalSmoothingProvidesBoundedTailAndHarmonicProfilesV1
    (A : Measure ℝ) [IsProbabilityMeasure A] (hSupport : A (Iio 0) = 0)
    (hMean : (∫⁻ y, ENNReal.ofReal y ∂A) = ⊤) (l : ℝ) (hl : 0 < l) :
    ∃ (Z : ℝ → ℝ) (c C : ℝ) (K : ENNReal), 0 < c ∧ 0 < C ∧
      (∀ x : ℝ, Z x = c * ∫ z, max 0 (l+1 - |x-z|) ∂(Kyprianou.Ch05.renewalMeasure A)) ∧
      UniformContinuous Z ∧ (∀ x, 0 ≤ Z x ∧ Z x ≤ 1) ∧
      (∀ x : ℝ, ((Kyprianou.Ch05.renewalMeasure A) (Ioc x (x+l))).toReal ≤ C * Z x) ∧
      (∀ᶠ x in atTop, Z x = ∫ y, Z (x-y) ∂A) ∧ K ≠ ⊤ ∧
      ∀ x, (∫⁻ s in Ici (0:ℝ), A (Ioi s) * ENNReal.ofReal (Z (x-s)) ∂volume) ≤ K := by sorry
