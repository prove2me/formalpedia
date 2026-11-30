-- Prove2me | Theorems.hex_4b.hex_57.Thm_GaussianSobolev_mollify_L2_convergence_continuous
-- name    : GaussianSobolev.mollify_L2_convergence_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:34:35.631498+00:00
-- url     : https://prove2.me/theorems/4b577998-18fa-5c58-9ead-220faa21a101
-- title:
--   Gaussian Sobolev: mollify L2 convergence continuous
-- statement:
--   Mollification of continuous compactly supported functions converges in L².
--       This uses uniform convergence on compact sets + finite measure on the support.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L574-L738
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L574-L738

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology Convolution Pointwise
open GaussianSobolev
variable {n : ℕ}
set_option maxHeartbeats 400000

theorem GaussianSobolev.mollify_L2_convergence_continuous {n : ℕ} {g : E n → ℝ} {R : ℝ} (hR : 0 < R)
    (hg_cont : Continuous g) (hg_supp : tsupport g ⊆ Metric.closedBall 0 (2 * R)) :
    Filter.Tendsto (fun ε => eLpNorm (mollify ε g - g) 2 volume)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by sorry
