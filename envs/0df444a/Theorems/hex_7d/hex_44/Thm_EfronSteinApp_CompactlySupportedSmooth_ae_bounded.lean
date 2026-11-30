-- Prove2me | Theorems.hex_7d.hex_44.Thm_EfronSteinApp_CompactlySupportedSmooth_ae_bounded
-- name    : EfronSteinApp.CompactlySupportedSmooth.ae_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:13:13.320007+00:00
-- url     : https://prove2.me/theorems/7d449afc-7faf-5b23-b143-51ef28651a69
-- title:
--   Compactly Supported Smooth: ae bounded
-- statement:
--   A compactly supported smooth function composed with any random variable is bounded a.e.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L76-L80
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L76-L80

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
variable {Ω : Type*}
variable [MeasurableSpace Ω]

theorem EfronSteinApp.CompactlySupportedSmooth.ae_bounded {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f)
    {P : Measure Ω} {X : Ω → ℝ} :
    ∃ C : ℝ, ∀ᵐ ω ∂P, ‖f (X ω)‖ ≤ C := by sorry
