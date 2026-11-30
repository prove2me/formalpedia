-- Prove2me | Theorems.hex_67.hex_77.Thm_LeastSquares_empiricalProcess_error_eq
-- name    : LeastSquares.empiricalProcess_error_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:16:59.148641+00:00
-- url     : https://prove2.me/theorems/677744b7-c5d9-5ac4-bb91-1aff2dc08965
-- title:
--   Least Squares: empirical Process error eq
-- statement:
--   Empirical process evaluated at the error Δ̂ = f̂ - f*.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/CriticalRadius.lean#L140-L144
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/CriticalRadius.lean#L140-L144

import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_ea.hex_ec.Def_SLT_LeastSquares_BasicInequality
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_45.hex_dc.Def_SLT_LeastSquares_CriticalRadius
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real
open LeastSquares
variable {n : ℕ} {X : Type*}

theorem LeastSquares.empiricalProcess_error_eq {n : ℕ} {X : Type*} (M : RegressionModel n X)
    (f_hat : X → ℝ) (w : Fin n → ℝ) :
    (n : ℝ)⁻¹ * ∑ i, w i * (f_hat (M.x i) - M.f_star (M.x i)) =
    empiricalProcess n M.x (fun y => f_hat y - M.f_star y) w := by sorry
