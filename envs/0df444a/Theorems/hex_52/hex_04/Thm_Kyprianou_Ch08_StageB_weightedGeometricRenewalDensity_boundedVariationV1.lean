-- Prove2me | Theorems.hex_52.hex_04.Thm_Kyprianou_Ch08_StageB_weightedGeometricRenewalDensity_boundedVariationV1
-- name    : Kyprianou.Ch08.StageB.weightedGeometricRenewalDensity_boundedVariationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:40:02.654052+00:00
-- url     : https://prove2.me/theorems/52045166-3bb1-5eae-9ad5-57a87ad3b501
-- title:
--   Bounded variation of the weighted geometric renewal density
-- statement:
--   The coordinate-weighted renewal density of an integrable nonnegative subcritical kernel has bounded variation whenever the weighted kernel has bounded variation and the weighted density is bounded.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_c0.hex_14.Thm_Kyprianou_Ch08_StageB_boundedConvolutionFixedPointVariationV1
import Theorems.hex_dd.hex_07.Thm_Kyprianou_Ch08_StageB_boundedVariationOfConvolutionL1BoundV1
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Ring

open Filter Set MeasureTheory Kyprianou.Ch08.StageB
open scoped ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.weightedGeometricRenewalDensity_boundedVariationV1 (K R : ℝ → ℝ) (hKm : Measurable K) (hRm : Measurable R)
    (hKI : Integrable K volume) (hRI : Integrable R volume)
    (hKp : ∀ x, 0 ≤ K x) (hKmass : (∫ y : ℝ, K y) < 1)
    (hKBV : BoundedVariationOn (fun x : ℝ => x*K x) univ)
    (M : ℝ) (hM : 0 ≤ M) (hRbd : ∀ x, |x*R x| ≤ M)
    (hEq : ∀ x, R x = K x + ∫ y : ℝ, K y * R (x-y)) :
    BoundedVariationOn (fun x : ℝ => x*R x) univ := by sorry
