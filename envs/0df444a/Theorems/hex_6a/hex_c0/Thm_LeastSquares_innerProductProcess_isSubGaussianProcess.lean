-- Prove2me | Theorems.hex_6a.hex_c0.Thm_LeastSquares_innerProductProcess_isSubGaussianProcess
-- name    : LeastSquares.innerProductProcess_isSubGaussianProcess
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:44:21.241667+00:00
-- url     : https://prove2.me/theorems/6ac01e88-c81f-52b7-af51-e47bcc487c5f
-- title:
--   Least Squares: inner Product Process is Sub Gaussian Process
-- statement:
--   The inner product process Z_v(w) = (1/n)Σᵢ wᵢvᵢ is sub-Gaussian with parameter σ = 1/√n.
--
--   This bridges sub-Gaussianity from function space to EmpiricalSpace via the MGF bound.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L227-L284
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L227-L284

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric GaussianMeasure
open LeastSquares
variable {X : Type*}

theorem LeastSquares.innerProductProcess_isSubGaussianProcess (n : ℕ) (hn : 0 < n) :
    let μ := stdGaussianPi n
    let Z := fun (v : EmpiricalSpace n) (w : Fin n → ℝ) => innerProductProcess n v w
    let σ := subGaussianParam n  -- = 1/√n
    IsSubGaussianProcess μ Z σ := by sorry
