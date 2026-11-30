-- Prove2me | Theorems.hex_d2.hex_f1.Thm_LeastSquares_CriticalInequalitySet_nonempty_of_bounded
-- name    : LeastSquares.CriticalInequalitySet_nonempty_of_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:16:58.661569+00:00
-- url     : https://prove2.me/theorems/d2f189da-f0fa-5fdc-bea8-f32d9adf0eab
-- title:
--   Least Squares: Critical Inequality Set nonempty of bounded
-- statement:
--   Simplified version: If the Gaussian complexity is uniformly bounded, CI set is nonempty
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/CriticalRadius.lean#L131-L137
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/CriticalRadius.lean#L131-L137

import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_ea.hex_ec.Def_SLT_LeastSquares_BasicInequality
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_45.hex_dc.Def_SLT_LeastSquares_CriticalRadius
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real
open LeastSquares
variable {n : ℕ} {X : Type*}

theorem LeastSquares.CriticalInequalitySet_nonempty_of_bounded {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {H : Set (X → ℝ)} {x : Fin n → X}
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ δ : ℝ, 0 < δ → LocalGaussianComplexity n H δ x ≤ M) :
    (CriticalInequalitySet n σ H x).Nonempty := by sorry
