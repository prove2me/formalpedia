-- Prove2me | Theorems.hex_5f.hex_31.Thm_DirichletTransform_carlsonRepeatedIntegral_eq_unweightedAverage
-- name    : DirichletTransform.carlsonRepeatedIntegral_eq_unweightedAverage
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:58:29.870736+00:00
-- url     : https://prove2.me/theorems/5f317681-7af4-5824-acff-85460332d54e
-- title:
--   Dirichlet Transform: carlson Repeated Integral eq unweighted Average
-- statement:
--   Carlson's equation 5.5(10): an `n`-fold repeated integral is an unweighted Dirichlet
--   average with `n` nodes coalesced at the base point and one node at the endpoint.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/NewtonTaylor.lean#L481-L490
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/NewtonTaylor.lean#L481-L490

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

theorem DirichletTransform.carlsonRepeatedIntegral_eq_unweightedAverage
    {Ω : Set ℂ} (hΩopen : IsOpen Ω) (hΩconv : Convex ℝ Ω)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω)
    {a x : ℂ} (ha : a ∈ Ω) (hx : x ∈ Ω) (n : ℕ) :
    carlsonRepeatedIntegral n a f x =
      (x - a) ^ n / (n.factorial : ℂ) *
        carlsonUnweightedAverage (Fin.snoc (fun _ : Fin n => a) x) f := by sorry
