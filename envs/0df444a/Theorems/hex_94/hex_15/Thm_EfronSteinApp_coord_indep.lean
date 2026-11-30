-- Prove2me | Theorems.hex_94.hex_15.Thm_EfronSteinApp_coord_indep
-- name    : EfronSteinApp.coord_indep
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:13:54.563334+00:00
-- url     : https://prove2.me/theorems/9415642b-c4b3-50de-b5ad-e0d406a0a8f9
-- title:
--   Efron Stein App: coord indep
-- statement:
--   Coordinate projections are independent.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L376-L384
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L376-L384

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

theorem EfronSteinApp.coord_indep : iIndepFun (fun i : Fin n => (fun x : RademacherSpace n => x i))
    (rademacherProductMeasure n) := by sorry
