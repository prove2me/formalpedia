-- Prove2me | Theorems.hex_77.hex_df.Thm_LeastSquares_empiricalNorm_smul
-- name    : LeastSquares.empiricalNorm_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:43:47.785235+00:00
-- url     : https://prove2.me/theorems/77dfa639-d087-515f-bf10-fd98f3933045
-- title:
--   Least Squares: empirical Norm smul
-- statement:
--   Empirical norm scales by absolute value of the scalar
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L299-L306
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L299-L306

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

theorem LeastSquares.empiricalNorm_smul (n : ℕ) (α : ℝ) (f : Fin n → ℝ) :
    empiricalNorm n (α • f) = |α| * empiricalNorm n f := by sorry
