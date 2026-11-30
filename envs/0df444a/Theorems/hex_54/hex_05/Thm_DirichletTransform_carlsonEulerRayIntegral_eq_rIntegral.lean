-- Prove2me | Theorems.hex_54.hex_05.Thm_DirichletTransform_carlsonEulerRayIntegral_eq_rIntegral
-- name    : DirichletTransform.carlsonEulerRayIntegral_eq_rIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:51:44.571289+00:00
-- url     : https://prove2.me/theorems/5405d2f8-3087-5ff1-8967-1a5231ea078c
-- title:
--   Dirichlet Transform: carlson Euler Ray Integral eq r Integral
-- statement:
--   Carlson's Formulas 8.1-2 and 8.1-3, with the principal-log compatibility hypothesis
--   needed to extract the ray-direction powers.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/IntegralEvaluation.lean#L124-L177
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/IntegralEvaluation.lean#L124-L177

module
public import Definitions.hex_88.hex_86.Def_Carlson_R_SingleIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Definitions.hex_8b.hex_39.Def_Carlson_R_IntegralEvaluation
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonEulerRayIntegral_eq_rIntegral
    {a a' : ℂ} {b p w : ι → ℂ}
    (ha : 0 < a.re) (ha' : 0 < a'.re)
    (hsum : a + a' = ∑ i, b i) (hb : b ∈ mvBetaConvergent)
    (hw : ∀ i, w i ≠ 0)
    (hray : ∀ i, ∀ s : ℝ, 0 ≤ s → p i + (s : ℂ) * w i ≠ 0)
    (hlog : CompatibleCarlsonRayLogs p w)
    (hvars : (fun i => p i / w i) ∈ carlsonRVariableDomain) :
    carlsonEulerRayIntegral a b p w =
      betaIntegral a a' * (∏ i, (w i) ^ (-b i)) *
        carlsonRIntegral (-a') b (fun i => p i / w i) := by sorry
