-- Prove2me | Theorems.hex_bd.hex_91.Thm_EfronSteinApp_aPlus_aMinus_eps_neg
-- name    : EfronSteinApp.aPlus_aMinus_eps_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:00:29.045135+00:00
-- url     : https://prove2.me/theorems/bd9183c9-508d-500c-af1f-ff98f83852bf
-- title:
--   Efron Stein App: a Plus a Minus eps neg
-- statement:
--   When εᵢ = -1: a⁺ = Sₙ + 2/√n and a⁻ = Sₙ
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L185-L192
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L185-L192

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

theorem EfronSteinApp.aPlus_aMinus_eps_neg (ε : ℕ → Ω → ℝ) (i : Fin n) (ω : Ω) (h : ε i ω = -1) :
    aPlus ε i ω = rademacherSum ε n ω + 2 / Real.sqrt n ∧
    aMinus ε i ω = rademacherSum ε n ω := by sorry
