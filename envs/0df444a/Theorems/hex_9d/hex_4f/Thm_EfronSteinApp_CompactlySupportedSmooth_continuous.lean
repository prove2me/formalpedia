-- Prove2me | Theorems.hex_9d.hex_4f.Thm_EfronSteinApp_CompactlySupportedSmooth_continuous
-- name    : EfronSteinApp.CompactlySupportedSmooth.continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:59:47.16642+00:00
-- url     : https://prove2.me/theorems/9d4fd2e4-6084-51dc-aefd-b83f4b7eb1a7
-- title:
--   Compactly Supported Smooth: continuous
-- statement:
--   A `C²` compactly supported function is continuous.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L51-L53
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L51-L53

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

theorem EfronSteinApp.CompactlySupportedSmooth.continuous {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    Continuous f := by sorry
