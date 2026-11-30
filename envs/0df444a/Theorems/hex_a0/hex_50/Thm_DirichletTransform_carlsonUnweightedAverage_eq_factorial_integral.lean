-- Prove2me | Theorems.hex_a0.hex_50.Thm_DirichletTransform_carlsonUnweightedAverage_eq_factorial_integral
-- name    : DirichletTransform.carlsonUnweightedAverage_eq_factorial_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:18:37.915715+00:00
-- url     : https://prove2.me/theorems/a050b3bf-bd6a-53d8-9851-a3c4ea028ddb
-- title:
--   Dirichlet Transform: carlson Unweighted Average eq factorial integral
-- statement:
--   Unweighted probability normalization in finite coordinates.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/NewtonTaylor.lean#L111-L117
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/NewtonTaylor.lean#L111-L117

module
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Definitions.hex_c7.hex_7b.Def_Dirichlet_Average_Real
public import Definitions.hex_6c.hex_e8.Def_StdSimplexMeasure_SimplexFTC
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Definitions.hex_ba.hex_c1.Def_Dirichlet_Average_NewtonTaylor
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonUnweightedAverage_eq_factorial_integral (z : Fin (n + 1) → ℂ) (f : ℂ → ℂ) :
    carlsonUnweightedAverage z f = (n.factorial : ℂ) *
      ∫ u in Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1)), f (carlsonAffineForm z u) ∂Measure.stdSimplexMeasure := by sorry
