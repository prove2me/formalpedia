-- Prove2me | Theorems.hex_90.hex_38.Thm_EfronSteinApp_sq_diff_condExp_eq_quarter_sq_diff
-- name    : EfronSteinApp.sq_diff_condExp_eq_quarter_sq_diff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:00:35.174888+00:00
-- url     : https://prove2.me/theorems/90384275-e89f-596c-9241-af0f806a550d
-- title:
--   Efron Stein App: sq diff cond Exp eq quarter sq diff
-- statement:
--   Key identity: (Z - E^{(i)}[Z])² = (1/4)(Z⁺ - Z⁻)²
--   This is because:
--   - When εᵢ = +1: Z = Z⁺, so Z - E^{(i)}[Z] = Z⁺ - (Z⁺+Z⁻)/2 = (Z⁺-Z⁻)/2
--   - When εᵢ = -1: Z = Z⁻, so Z - E^{(i)}[Z] = Z⁻ - (Z⁺+Z⁻)/2 = -(Z⁺-Z⁻)/2
--   In both cases, the square is (1/4)(Z⁺-Z⁻)²
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L254-L264
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L254-L264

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

theorem EfronSteinApp.sq_diff_condExp_eq_quarter_sq_diff (f : ℝ → ℝ) (ε : ℕ → Ω → ℝ) (i : Fin n)
    (ω : Ω) (hε : ε i ω = 1 ∨ ε i ω = -1) :
    (f (rademacherSum ε n ω) - (ZPlus f ε i ω + ZMinus f ε i ω) / 2)^2 =
    (1/4) * (ZPlus f ε i ω - ZMinus f ε i ω)^2 := by sorry
