-- Prove2me | Theorems.hex_ba.hex_5d.Thm_LeastSquares_empiricalProcess_sub
-- name    : LeastSquares.empiricalProcess_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:42:18.319897+00:00
-- url     : https://prove2.me/theorems/ba5dc725-c73d-5e62-b106-249678a97fab
-- title:
--   Least Squares: empirical Process sub
-- statement:
--   Empirical process is linear in g
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/SubGaussianity.lean#L47-L50
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/SubGaussianity.lean#L47-L50

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {X : Type*}

theorem LeastSquares.empiricalProcess_sub (n : ℕ) (x : Fin n → X) (g₁ g₂ : X → ℝ) (w : Fin n → ℝ) :
    empiricalProcess n x g₁ w - empiricalProcess n x g₂ w =
    empiricalProcess n x (fun y => g₁ y - g₂ y) w := by sorry
