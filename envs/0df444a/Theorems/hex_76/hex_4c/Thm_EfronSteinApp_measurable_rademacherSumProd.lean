-- Prove2me | Theorems.hex_76.hex_4c.Thm_EfronSteinApp_measurable_rademacherSumProd
-- name    : EfronSteinApp.measurable_rademacherSumProd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:00:04.208391+00:00
-- url     : https://prove2.me/theorems/764c548c-6c01-55d0-a0c1-812628d0b26f
-- title:
--   Efron Stein App: measurable rademacher Sum Prod
-- statement:
--   The Rademacher sum is measurable.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L391-L396
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L391-L396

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
variable (n : ℕ)

theorem EfronSteinApp.measurable_rademacherSumProd : Measurable (rademacherSumProd n) := by sorry
