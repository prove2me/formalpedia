-- Prove2me | Theorems.hex_d5.hex_bf.Thm_LeastSquares_critical_radius_exists_of_complexity_bound
-- name    : LeastSquares.critical_radius_exists_of_complexity_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:47:41.488765+00:00
-- url     : https://prove2.me/theorems/d5bfeb4e-73ab-57aa-b147-a1ec2fd17b73
-- title:
--   Least Squares: critical radius exists of complexity bound
-- statement:
--   Bounded Gaussian complexity implies existence of δ satisfying CI.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/CriticalRadius.lean#L97-L128
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/CriticalRadius.lean#L97-L128

import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_ea.hex_ec.Def_SLT_LeastSquares_BasicInequality
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_45.hex_dc.Def_SLT_LeastSquares_CriticalRadius
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real
open LeastSquares
variable {n : ℕ} {X : Type*}

theorem LeastSquares.critical_radius_exists_of_complexity_bound {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {H : Set (X → ℝ)} {x : Fin n → X}
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ δ : ℝ, 0 < δ → LocalGaussianComplexity n H δ x ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ satisfiesCriticalInequality n σ δ H x := by sorry
