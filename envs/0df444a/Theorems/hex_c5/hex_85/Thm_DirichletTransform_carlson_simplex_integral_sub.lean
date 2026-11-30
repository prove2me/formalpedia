-- Prove2me | Theorems.hex_c5.hex_85.Thm_DirichletTransform_carlson_simplex_integral_sub
-- name    : DirichletTransform.carlson_simplex_integral_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:43:28.872258+00:00
-- url     : https://prove2.me/theorems/c585098e-e036-5e35-b625-a3a33776e2be
-- title:
--   Dirichlet Transform: carlson simplex integral sub
-- statement:
--   The simplex fundamental theorem of calculus for a holomorphic kernel.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/NewtonTaylor.lean#L155-L213
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/NewtonTaylor.lean#L155-L213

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

theorem DirichletTransform.carlson_simplex_integral_sub
    {Ω : Set ℂ} (hΩconv : Convex ℝ Ω) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω)
    (z : Fin n → ℂ) (hz : Set.range z ⊆ Ω) {x y : ℂ} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    (∫ v in posSimplexFin n 1, f (carlsonAffineForm (Fin.snoc z x) (finSimplexPoint v))) -
      (∫ v in posSimplexFin n 1, f (carlsonAffineForm (Fin.snoc z y) (finSimplexPoint v))) =
      (x - y) * ∫ v in posSimplexFin (n + 1) 1,
        deriv f (carlsonAffineForm (Fin.snoc (Fin.snoc z x) y) (finSimplexPoint v)) := by sorry
