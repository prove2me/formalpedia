-- Prove2me | Theorems.hex_73.hex_a3.Thm_DirichletTransform_TwoVariable_rIntegral_firstQuadratic
-- name    : DirichletTransform.TwoVariable.rIntegral_firstQuadratic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:16:12.764229+00:00
-- url     : https://prove2.me/theorems/73a3e151-89dc-5a04-80bf-cb2995c956de
-- title:
--   Two Variable: r Integral first Quadratic
-- statement:
--   Carlson's first quadratic transformation 6.9-3 on a common native integral domain.
--
--   The extra convergence hypotheses make both sides genuine Dirichlet integrals. The larger
--   parameter domain is treated separately in `QuadraticContinuation` and `EqualParameter`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/Quadratic/Integral.lean#L353-L405
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/Quadratic/Integral.lean#L353-L405

module
public import Definitions.hex_4b.hex_b4.Def_Carlson_TwoVariable_Quadratic_Polynomial
public import Definitions.hex_cf.hex_83.Def_Carlson_TwoVariable_R
public import Definitions.hex_92.hex_48.Def_Carlson_TwoVariable_QuadraticSeries
public import Definitions.hex_58.hex_9f.Def_Carlson_TwoVariable_Quadratic_Integral
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.rIntegral_firstQuadratic (t β x y : ℂ)
    (hbleft : pair β β ∈ mvBetaConvergent)
    (hbright : pair (β + t) (1 / 2 - t) ∈ mvBetaConvergent)
    (hz : FirstQuadraticDomain x y) :
    rIntegral (2 * t) β β x y =
      rIntegral t (β + t) (1 / 2 - t)
        (arithmeticMeanSq x y) (geometricMeanSq x y) := by sorry
