-- Prove2me | Theorems.hex_bd.hex_ba.Thm_EfronSteinApp_coord_isRademacher
-- name    : EfronSteinApp.coord_isRademacher
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:00:44.09256+00:00
-- url     : https://prove2.me/theorems/bdbaae96-eb7c-5af8-8ed4-223045072fde
-- title:
--   Efron Stein App: coord is Rademacher
-- statement:
--   Coordinate projection is a Rademacher random variable.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L366-L373
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L366-L373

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

theorem EfronSteinApp.coord_isRademacher (i : Fin n) :
    IsRademacher (rademacherProductMeasure n) (fun x : RademacherSpace n => x i) := by sorry
