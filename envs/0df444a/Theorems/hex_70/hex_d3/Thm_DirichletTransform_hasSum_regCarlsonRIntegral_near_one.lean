-- Prove2me | Theorems.hex_70.hex_d3.Thm_DirichletTransform_hasSum_regCarlsonRIntegral_near_one
-- name    : DirichletTransform.hasSum_regCarlsonRIntegral_near_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:26:07.293858+00:00
-- url     : https://prove2.me/theorems/70d37c1c-dbed-566e-8387-876e67ea7d5c
-- title:
--   Dirichlet Transform: has Sum reg Carlson RIntegral near one
-- statement:
--   The regularized R-integral has its R-polynomial expansion near the all-one variable.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SingleIntegral/Series.lean#L177-L246
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SingleIntegral/Series.lean#L177-L246

module
public import Definitions.hex_5b.hex_af.Def_Carlson_R_SlitPlane
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_02.hex_a3.Def_Pochhammer_BinomialSeries
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Definitions.hex_29.hex_8e.Def_Carlson_RPolynomial_PowerSeries
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_f2.hex_d4.Def_Carlson_RPolynomial_Generating
public import Definitions.hex_2b.hex_b8.Def_Carlson_R_SingleIntegral_Series
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
set_option maxHeartbeats 2000000

theorem DirichletTransform.hasSum_regCarlsonRIntegral_near_one
    (a : ℂ) (b y : ι → ℂ) (hb : b ∈ mvBetaConvergent)
    (hy : ∀ i, ‖y i‖ < 1) :
    HasSum (fun n : ℕ =>
      (ascPochhammer ℂ n).eval a / (n.factorial : ℂ) * regCarlsonR n y b)
      (regCarlsonRIntegral (-a) b (fun i => 1 - y i)) := by sorry
