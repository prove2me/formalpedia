-- Prove2me | Theorems.hex_d4.hex_c2.Thm_EfronSteinApp_rademacher_values_ae
-- name    : EfronSteinApp.rademacher_values_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:00:38.814259+00:00
-- url     : https://prove2.me/theorems/d4c2f68b-803e-52d7-96f7-8f795c5cf966
-- title:
--   Efron Stein App: rademacher values ae
-- statement:
--   Rademacher random variables take values in {-1, 1} almost surely.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L324-L346
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L324-L346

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

theorem EfronSteinApp.rademacher_values_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ε : Ω → ℝ} (hε : IsRademacher P ε) :
    ∀ᵐ ω ∂P, ε ω = 1 ∨ ε ω = -1 := by sorry
