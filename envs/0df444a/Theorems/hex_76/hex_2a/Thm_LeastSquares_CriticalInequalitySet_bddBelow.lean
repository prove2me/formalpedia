-- Prove2me | Theorems.hex_76.hex_2a.Thm_LeastSquares_CriticalInequalitySet_bddBelow
-- name    : LeastSquares.CriticalInequalitySet_bddBelow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:47:39.524264+00:00
-- url     : https://prove2.me/theorems/762a1005-aa3c-575e-b0b8-83cd0be54235
-- title:
--   Least Squares: Critical Inequality Set bdd Below
-- statement:
--   The Least Squares construction uses the Critical Inequality Set bdd Below property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/CriticalRadius.lean#L46-L48
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/CriticalRadius.lean#L46-L48

import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_ea.hex_ec.Def_SLT_LeastSquares_BasicInequality
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_45.hex_dc.Def_SLT_LeastSquares_CriticalRadius
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real
open LeastSquares
variable {n : ℕ} {X : Type*}

theorem LeastSquares.CriticalInequalitySet_bddBelow {n : ℕ} {σ : ℝ} {H : Set (X → ℝ)} {x : Fin n → X} :
    BddBelow (CriticalInequalitySet n σ H x) := by sorry
