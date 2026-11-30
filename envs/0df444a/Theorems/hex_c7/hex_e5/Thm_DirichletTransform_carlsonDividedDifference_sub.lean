-- Prove2me | Theorems.hex_c7.hex_e5.Thm_DirichletTransform_carlsonDividedDifference_sub
-- name    : DirichletTransform.carlsonDividedDifference_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:18:39.608237+00:00
-- url     : https://prove2.me/theorems/c7e5f5c9-c671-525a-8d87-738b8165f1da
-- title:
--   Dirichlet Transform: carlson Divided Difference sub
-- statement:
--   **Carlson 5.5-1.** Divided differences defined by unweighted Dirichlet averages satisfy
--   the usual first-order recurrence, including at coincident nodes.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/NewtonTaylor.lean#L312-L322
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/NewtonTaylor.lean#L312-L322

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

theorem DirichletTransform.carlsonDividedDifference_sub
    {Ω : Set ℂ} (hΩopen : IsOpen Ω) (hΩconv : Convex ℝ Ω)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω)
    (z : Fin n → ℂ) (hz : Set.range z ⊆ Ω) {x y : ℂ} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    carlsonDividedDifference n f (Fin.snoc z x) -
        carlsonDividedDifference n f (Fin.snoc z y) =
      (x - y) * carlsonDividedDifference (n + 1) f (Fin.snoc (Fin.snoc z x) y) := by sorry
