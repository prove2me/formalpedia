-- Prove2me | Theorems.hex_5d.hex_9e.Thm_Kyprianou_Ch08_StageB_descendingRenewalSeriesBothTransformsV1
-- name    : Kyprianou.Ch08.StageB.descendingRenewalSeriesBothTransformsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:39:48.520716+00:00
-- url     : https://prove2.me/theorems/5d9e50ea-2e90-5288-b46b-171198375af4
-- title:
--   Geometric descending renewal series and its two Laplace transforms
-- statement:
--   For an absolutely continuous measure on the nonnegative half-line with mass below one, the sum of its convolution powers is a finite renewal measure. Its Laplace transform is the geometric reciprocal of one minus the kernel transform, and the Laplace transform of its cumulative function has an additional reciprocal frequency factor.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_b6.hex_d9.Def_Kyprianou_Ch08_Exercise83And810Drift_v3
import Theorems.hex_8f.hex_f6.Thm_AvramDividend_Classical_geometric_renewal_explicit_powers_laplace_ac
import Theorems.hex_55.hex_d8.Thm_AvramDividend_Classical_positiveLaplace_geometric_measure_sum
import Theorems.hex_d1.hex_be.Thm_AvramDividend_Classical_positiveLaplace_lintegral_conv
import Mathlib.Tactic.FunProp

open MeasureTheory Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.descendingRenewalSeriesBothTransformsV1 (ν : Measure ℝ) (hsupp : ν (Iio 0) = 0)
    (hac : ν ≪ (volume : Measure ℝ)) (hgap : ν univ < 1) :
    ∃ β : Measure ℝ, β univ ≠ ⊤ ∧ β (Iio 0) = 0 ∧
      β.restrict (Ioi 0) ≪ (volume : Measure ℝ) ∧
      (∀ A : Set ℝ, MeasurableSet A → β A = ∑' n : ℕ, measureConvolvePow ν n A) ∧
      ∀ s : ℝ, 0 < s →
        let a := ∫⁻ z, ENNReal.ofReal (Real.exp (-s * z)) ∂ν
        (∫⁻ z, ENNReal.ofReal (Real.exp (-s * z)) ∂β) = (1 - a)⁻¹ ∧
        (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s * x)) * β (Iic x)) =
          ENNReal.ofReal (1 / s) * (1 - a)⁻¹ := by sorry
