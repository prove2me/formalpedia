-- Prove2me | Theorems.hex_6c.hex_b4.Thm_LeastSquares_EmpiricalSpace_continuous_coord
-- name    : LeastSquares.EmpiricalSpace.continuous_coord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:44:57.296398+00:00
-- url     : https://prove2.me/theorems/6cb45a58-2c30-59a7-95cb-d333736e0d1e
-- title:
--   Empirical Space: continuous coord
-- statement:
--   Coordinate projection is continuous in EmpiricalSpace.
--       The key bound is |v i| ≤ √n · empiricalNorm n v.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L839-L874
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L839-L874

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

theorem LeastSquares.EmpiricalSpace.continuous_coord (n : ℕ) (i : Fin n) :
    Continuous (fun v : EmpiricalSpace n => v i) := by sorry
