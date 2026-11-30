-- Prove2me | Theorems.hex_ad.hex_d4.Thm_EfronSteinApp_sq_diff_flipped_eq_sq_ZPlus_ZMinus
-- name    : EfronSteinApp.sq_diff_flipped_eq_sq_ZPlus_ZMinus
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:00:35.748794+00:00
-- url     : https://prove2.me/theorems/add4b469-f5d7-5373-88f5-781812e929d7
-- title:
--   Efron Stein App: sq diff flipped eq sq ZPlus ZMinus
-- statement:
--   The squared difference (Z - Z^{(i)})² equals (Z⁺ - Z⁻)²
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L267-L304
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L267-L304

import Definitions.hex_13.hex_cd.Def_SLT_GaussianPoincare_RademacherApprox
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Normed.Group.Bounded
import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology
open EfronSteinApp
open RademacherApprox
variable {Ω : Type*} {n : ℕ}

theorem EfronSteinApp.sq_diff_flipped_eq_sq_ZPlus_ZMinus (f : ℝ → ℝ) (ε : ℕ → Ω → ℝ) (i : Fin n)
    (ω : Ω) (hε : ε i ω = 1 ∨ ε i ω = -1) :
    (f (rademacherSum ε n ω) - f (rademacherSumFlipped ε i ω))^2 =
    (ZPlus f ε i ω - ZMinus f ε i ω)^2 := by sorry
