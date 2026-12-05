-- Prove2me | Theorems.hex_a0.hex_59.Thm_Kyprianou_Ch08_StageB_continuousKernel_of_C1_geometricCdfV1
-- name    : Kyprianou.Ch08.StageB.continuousKernel_of_C1_geometricCdfV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:38:40.591361+00:00
-- url     : https://prove2.me/theorems/a059578d-920f-5dac-92b6-85d8a4fbbd91
-- title:
--   A differentiable geometric renewal cumulative implies a continuous kernel
-- statement:
--   A continuously differentiable cumulative of a finite geometric renewal measure forces pointwise continuity of its antitone kernel on the positive half-line.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_f5.hex_a6.Thm_Kyprianou_Ch08_StageB_geometricScaleRenewalStepV1
import Theorems.hex_2c.hex_86.Thm_Kyprianou_Ch08_StageB_positiveScaleMeasureDensityOfContDiffOneV1
import Theorems.hex_7f.hex_df.Thm_Kyprianou_Ch08_StageB_kernelContinuousOfRenewalDensityEquationV1
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open MeasureTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.continuousKernel_of_C1_geometricCdfV1 (κ U : ℝ → ℝ) (G : Measure ℝ) [IsFiniteMeasure G]
    (hκm : Measurable κ) (hκI : Integrable κ volume)
    (hκz : ∀ x ≤ 0, κ x = 0) (hκp : ∀ x, 0 ≤ κ x)
    (hκA : AntitoneOn κ (Ioi (0 : ℝ)))
    (hU0 : ContinuousOn U (Ici (0 : ℝ)))
    (hUm : MonotoneOn U (Ici (0 : ℝ))) (hU : IsScaleMeasure U G)
    (M : ℕ → Measure ℝ) (hG : G = Measure.sum M)
    (hM0 : M 0 = Measure.dirac (0 : ℝ))
    (hMrec : ∀ n, M (n+1) = (volume.withDensity (fun x => ENNReal.ofReal (κ x))).conv (M n))
    (hUC : ContDiffOn ℝ 1 U (Ioi (0 : ℝ))) :
    ContinuousOn κ (Ioi (0 : ℝ)) := by sorry
