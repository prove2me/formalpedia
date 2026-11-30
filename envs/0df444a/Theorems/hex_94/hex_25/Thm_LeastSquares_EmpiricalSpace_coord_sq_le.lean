-- Prove2me | Theorems.hex_94.hex_25.Thm_LeastSquares_EmpiricalSpace_coord_sq_le
-- name    : LeastSquares.EmpiricalSpace.coord_sq_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:44:56.657141+00:00
-- url     : https://prove2.me/theorems/942513a4-32a5-5f25-b658-91a3a0cb7627
-- title:
--   Empirical Space: coord sq le
-- statement:
--   Key bound: |v i|² ≤ n · empiricalNorm² n v for any coordinate i
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L826-L835
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L826-L835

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

theorem LeastSquares.EmpiricalSpace.coord_sq_le (n : ℕ) (i : Fin n) (v : EmpiricalSpace n) :
    (v i)^2 ≤ n * (empiricalNorm n v)^2 := by sorry
