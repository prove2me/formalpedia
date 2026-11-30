-- Prove2me | Theorems.hex_69.hex_2d.Thm_DirichletTransform_TwoVariable_FirstQuadraticDomain_affine
-- name    : DirichletTransform.TwoVariable.FirstQuadraticDomain.affine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:56:12.028925+00:00
-- url     : https://prove2.me/theorems/692d93d2-db6f-452c-963c-a8a468d04129
-- title:
--   First Quadratic Domain: affine
-- statement:
--   The branch-safe domain is preserved along the segment from the all-one nodes.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/Quadratic/Geometry.lean#L54-L84
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/Quadratic/Geometry.lean#L54-L84

module
public import Definitions.hex_7e.hex_18.Def_Carlson_TwoVariable_Basic
public import Definitions.hex_90.hex_43.Def_Carlson_R_Basic
public import Definitions.hex_d0.hex_0e.Def_Carlson_TwoVariable_Quadratic_Geometry
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.FirstQuadraticDomain.affine {x y : ℂ} (hz : FirstQuadraticDomain x y)
    {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    FirstQuadraticDomain (1 - (r : ℂ) + r * x) (1 - (r : ℂ) + r * y) := by sorry
