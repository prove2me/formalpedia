-- Prove2me | Theorems.hex_70.hex_3d.Thm_GaussianSobolev_mollify_tendsto_pointwise
-- name    : GaussianSobolev.mollify_tendsto_pointwise
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:34:18.775357+00:00
-- url     : https://prove2.me/theorems/703d2991-72ad-518f-8a10-4797f195895d
-- title:
--   Gaussian Sobolev: mollify tendsto pointwise
-- statement:
--   For continuous g, mollify ε g x → g x as ε → 0.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L157-L274
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L157-L274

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

theorem GaussianSobolev.mollify_tendsto_pointwise {n : ℕ} {g : E n → ℝ} (hg_cont : Continuous g) (x : E n) :
    Filter.Tendsto (fun ε => mollify ε g x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (g x)) := by sorry
