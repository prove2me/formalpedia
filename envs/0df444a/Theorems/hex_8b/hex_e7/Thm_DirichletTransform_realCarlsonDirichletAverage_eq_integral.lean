-- Prove2me | Theorems.hex_8b.hex_e7.Thm_DirichletTransform_realCarlsonDirichletAverage_eq_integral
-- name    : DirichletTransform.realCarlsonDirichletAverage_eq_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:05:23.134809+00:00
-- url     : https://prove2.me/theorems/8be7474e-a8d9-583b-9e33-20e0e428f623
-- title:
--   Dirichlet Transform: real Carlson Dirichlet Average eq integral
-- statement:
--   The probability-theoretic Carlson average has the expected density representation.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Real.lean#L33-L39
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Real.lean#L33-L39

module
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_f5.hex_a4.Def_Dirichlet_Average_Kernel
public import Definitions.hex_c7.hex_7b.Def_Dirichlet_Average_Real
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.realCarlsonDirichletAverage_eq_integral [Nonempty ι]
    {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) (z : ι → ℂ) (f : ℂ → ℂ) :
    realCarlsonDirichletAverage b z f =
      ∫ u in Convexity.StdSimplex.coordinateSet ℝ ι,
        (dirichletPdfReal b u : ℂ) * f (carlsonAffineForm z u)
          ∂stdSimplexMeasure := by sorry
