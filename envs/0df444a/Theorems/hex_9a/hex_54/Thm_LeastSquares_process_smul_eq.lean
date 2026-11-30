-- Prove2me | Theorems.hex_9a.hex_54.Thm_LeastSquares_process_smul_eq
-- name    : LeastSquares.process_smul_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:08:07.287604+00:00
-- url     : https://prove2.me/theorems/9a54c343-1cfb-5ebc-b5de-6998024018c4
-- title:
--   Least Squares: process smul eq
-- statement:
--   Process scaling identity
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Localization.lean#L131-L139
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Localization.lean#L131-L139

import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}

theorem LeastSquares.process_smul_eq {w : Fin n → ℝ} {h : X → ℝ} {x : Fin n → X} {α : ℝ} :
    α * ((n : ℝ)⁻¹ * ∑ i, w i * h (x i)) =
    (n : ℝ)⁻¹ * ∑ i, w i * (α • h) (x i) := by sorry
