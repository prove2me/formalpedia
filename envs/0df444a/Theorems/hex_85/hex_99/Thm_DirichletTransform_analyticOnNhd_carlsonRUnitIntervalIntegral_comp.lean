-- Prove2me | Theorems.hex_85.hex_99.Thm_DirichletTransform_analyticOnNhd_carlsonRUnitIntervalIntegral_comp
-- name    : DirichletTransform.analyticOnNhd_carlsonRUnitIntervalIntegral_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:30:37.070684+00:00
-- url     : https://prove2.me/theorems/8599480b-36f3-58f5-a81b-fbd0f200637b
-- title:
--   Dirichlet Transform: analytic On Nhd carlson RUnit Interval Integral comp
-- statement:
--   Joint analytic dependence of the beta-weighted single integral under analytic
--   substitutions, on its endpoint convergence domain and the full product slit plane.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SingleIntegralAnalytic.lean#L26-L134
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SingleIntegralAnalytic.lean#L26-L134

module
public import Definitions.hex_f2.hex_e0.Def_Carlson_R_SingleIntegral_UnitInterval
public import Definitions.hex_28.hex_e0.Def_SeveralComplexVariables_DominatedIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Definitions.hex_b3.hex_04.Def_Carlson_R_SingleIntegralAnalytic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem DirichletTransform.analyticOnNhd_carlsonRUnitIntervalIntegral_comp
    {U : Set (κ → ℂ)} {a a' : (κ → ℂ) → ℂ} {b z : (κ → ℂ) → ι → ℂ}
    (hU : IsOpen U) (ha : AnalyticOnNhd ℂ a U) (ha' : AnalyticOnNhd ℂ a' U)
    (hb : AnalyticOnNhd ℂ b U) (hz : AnalyticOnNhd ℂ z U)
    (hpos : ∀ p ∈ U, 0 < (a p).re ∧ 0 < (a' p).re)
    (hslit : ∀ p ∈ U, z p ∈ carlsonRSlitDomain) :
    AnalyticOnNhd ℂ (fun p => carlsonRUnitIntervalIntegral (a p) (a' p) (b p) (z p)) U := by sorry
