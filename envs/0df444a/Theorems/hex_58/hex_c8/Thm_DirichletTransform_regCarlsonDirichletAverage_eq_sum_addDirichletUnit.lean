-- Prove2me | Theorems.hex_58.hex_c8.Thm_DirichletTransform_regCarlsonDirichletAverage_eq_sum_addDirichletUnit
-- name    : DirichletTransform.regCarlsonDirichletAverage_eq_sum_addDirichletUnit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:51:45.56805+00:00
-- url     : https://prove2.me/theorems/58c8c9b1-5629-4fd8-bf85-653266067e3b
-- title:
--   Dirichlet Transform: reg Carlson Dirichlet Average eq sum add Dirichlet Unit
-- statement:
--   Regularized form of Carlson's relation 5.6-1(4): an average is the sum of its
--   one-coordinate positive parameter shifts.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Associated/Relations.lean#L18-L38
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Associated/Relations.lean#L18-L38

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Definitions.hex_ed.hex_e4.Def_Dirichlet_ParameterShift
public import Definitions.hex_f9.hex_5e.Def_Dirichlet_Average_Associated_Relations
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonDirichletAverage_eq_sum_addDirichletUnit
    {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) (z : ι → ℂ) (f : ℂ → ℂ)
    (hf : ContinuousOn (fun u : ι → ℝ ↦ f (carlsonAffineForm z u))
      (Convexity.StdSimplex.coordinateSet ℝ ι)) :
    regCarlsonDirichletAverage b z f =
      ∑ i, b i * regCarlsonDirichletAverage (addDirichletUnit b i) z f := by sorry
