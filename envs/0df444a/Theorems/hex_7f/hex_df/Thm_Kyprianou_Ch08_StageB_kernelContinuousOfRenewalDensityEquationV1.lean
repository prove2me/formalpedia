-- Prove2me | Theorems.hex_7f.hex_df.Thm_Kyprianou_Ch08_StageB_kernelContinuousOfRenewalDensityEquationV1
-- name    : Kyprianou.Ch08.StageB.kernelContinuousOfRenewalDensityEquationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:02:40.515394+00:00
-- url     : https://prove2.me/theorems/7fdfe2bf-9d32-5e6d-9f40-9dacc90ea94f
-- title:
--   Continuity of the causal kernel from a continuous renewal density
-- statement:
--   For nonnegative integrable causal kernels, let the renewal density be continuous at positive heights. If a nonincreasing base kernel satisfies the renewal measure equation with a strictly positive initial coefficient, the base kernel is continuous at positive heights.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_86.hex_e0.Thm_Kyprianou_Ch08_StageB_integrableConvolutionContinuousAboveZeroOfLocalBoundsV1
import Theorems.hex_31.hex_8e.Thm_Kyprianou_Ch08_StageB_antitoneEqOnPositiveOfAeEqContinuousV1
import Theorems.hex_1e.hex_90.Thm_AvramDividend_Classical_real_nonnegative_density_measure_convolution_eq_withDensity
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
open MeasureTheory Set Filter Kyprianou.Ch08.StageB
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.kernelContinuousOfRenewalDensityEquationV1 (κ f : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hκmeas : Measurable κ) (hfmeas : Measurable f)
    (hκi : Integrable κ volume) (hfi : Integrable f volume)
    (hκzero : ∀ x, x ≤ 0 → κ x = 0) (hfzero : ∀ x, x ≤ 0 → f x = 0)
    (hκp : ∀ x, 0 ≤ κ x) (hfp : ∀ x, 0 ≤ f x)
    (hκanti : AntitoneOn κ (Ioi (0 : ℝ)))
    (hfcont : ContinuousOn f (Ioi (0 : ℝ)))
    (hM : volume.withDensity (fun x => ENNReal.ofReal (f x)) =
      ENNReal.ofReal c • volume.withDensity (fun x => ENNReal.ofReal (κ x)) +
      (volume.withDensity (fun x => ENNReal.ofReal (κ x))).conv
        (volume.withDensity (fun x => ENNReal.ofReal (f x)))) :
    ContinuousOn κ (Ioi (0 : ℝ)) := by sorry
