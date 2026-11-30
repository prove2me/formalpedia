-- Prove2me | Theorems.hex_d6.hex_ed.Thm_P2M_LeastSquares_inner_abs_le_norm_mul_norm__ec5cb7dbff1a
-- name    : P2M_LeastSquares_inner_abs_le_norm_mul_norm__ec5cb7dbff1a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:44:37.860567+00:00
-- url     : https://prove2.me/theorems/d6ed0c00-859e-598c-92d4-455949e4d884
-- title:
--   P2 M Least Squares inner abs le norm mul norm  ec5cb7dbff1a: P2 M Least Squares inner abs le norm mul norm  ec5cb7dbff1a
-- statement:
--   Cauchy-Schwarz for sums: |Σ a_i b_i| ≤ √(Σ aᵢ²) * √(Σ bᵢ²)
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L393-L412
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L393-L412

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

theorem P2M_LeastSquares_inner_abs_le_norm_mul_norm__ec5cb7dbff1a (n : ℕ) (a b : Fin n → ℝ) :
    |∑ i, a i * b i| ≤ Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, b i ^ 2) := by sorry

alias «LeastSquares».«inner_abs_le_norm_mul_norm'» := P2M_LeastSquares_inner_abs_le_norm_mul_norm__ec5cb7dbff1a
