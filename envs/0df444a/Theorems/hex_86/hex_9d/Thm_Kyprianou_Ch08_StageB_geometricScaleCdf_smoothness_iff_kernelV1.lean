-- Prove2me | Theorems.hex_86.hex_9d.Thm_Kyprianou_Ch08_StageB_geometricScaleCdf_smoothness_iff_kernelV1
-- name    : Kyprianou.Ch08.StageB.geometricScaleCdf_smoothness_iff_kernelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:48:11.581037+00:00
-- url     : https://prove2.me/theorems/869d0677-c4c0-581d-9007-a49a4f158f77
-- title:
--   Smoothness of a geometric cumulative and its antitone kernel
-- statement:
--   Smoothness of a geometric cumulative and its antitone kernel.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_0c.hex_9c.Thm_Kyprianou_Ch08_StageB_nonnegativeAntitoneCausalKernel_eq_zero_of_zeroMassV1
import Theorems.hex_18.hex_1c.Thm_Kyprianou_Ch08_StageB_geometricCdf_constant_of_zeroKernelV1
import Theorems.hex_0c.hex_1c.Thm_Kyprianou_Ch08_StageB_positiveDensity_contDiffOn_iff_cumulativeV1
import Theorems.hex_88.hex_81.Thm_Kyprianou_Ch08_StageB_positiveCumulative_hasDerivAtV1
import Theorems.hex_4d.hex_99.Thm_Kyprianou_Ch08_StageB_continuousGeometricRenewalDensityV1
import Theorems.hex_ac.hex_cb.Thm_Kyprianou_Ch08_StageB_weightedAntitoneCausalKernelBoundedVariationV1
import Theorems.hex_52.hex_04.Thm_Kyprianou_Ch08_StageB_weightedGeometricRenewalDensity_boundedVariationV1
import Theorems.hex_a0.hex_59.Thm_Kyprianou_Ch08_StageB_continuousKernel_of_C1_geometricCdfV1
import Theorems.hex_dd.hex_a8.Thm_Kyprianou_Ch08_StageB_geometricRenewalDensity_contDiffOn_iffV1
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set intervalIntegral ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ContDiff
set_option autoImplicit false

open Kyprianou.Ch08 Kyprianou.Ch08.StageB

theorem Kyprianou.Ch08.StageB.geometricScaleCdf_smoothness_iff_kernelV1 (κ U : ℝ → ℝ) (G : Measure ℝ) [IsFiniteMeasure G] (ρ : ℝ)
    (hκm : Measurable κ) (hκI : Integrable κ volume)
    (hκz : ∀ x ≤ 0, κ x = 0) (hκp : ∀ x, 0 ≤ κ x)
    (hκA : AntitoneOn κ (Ioi (0 : ℝ)))
    (hρ : (∫ x : ℝ, κ x) = ρ) (hρsmall : ρ < (1 : ℝ)/2)
    (hU0 : ContinuousOn U (Ici (0 : ℝ))) (hU : IsScaleMeasure U G)
    (hCDF : ∀ x ≥ 0, U x = (G (Iic x)).toReal)
    (M : ℕ → Measure ℝ) (hG : G = Measure.sum M)
    (hM0 : M 0 = Measure.dirac (0 : ℝ))
    (hMrec : ∀ n, M (n+1) = (volume.withDensity (fun x => ENNReal.ofReal (κ x))).conv (M n))
    (n : ℕ) :
    ContDiffOn ℝ ((n : ℕ∞ω) + 1) U (Ioi (0 : ℝ)) ↔
      ContDiffOn ℝ n κ (Ioi (0 : ℝ)) := by sorry
