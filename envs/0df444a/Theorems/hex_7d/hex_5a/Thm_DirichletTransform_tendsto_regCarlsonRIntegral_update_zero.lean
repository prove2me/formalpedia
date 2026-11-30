-- Prove2me | Theorems.hex_7d.hex_5a.Thm_DirichletTransform_tendsto_regCarlsonRIntegral_update_zero
-- name    : DirichletTransform.tendsto_regCarlsonRIntegral_update_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:56.08986+00:00
-- url     : https://prove2.me/theorems/7d5a6caa-b548-5275-b3ae-bb5811b7eb90
-- title:
--   Dirichlet Transform: tendsto reg Carlson RIntegral update zero
-- statement:
--   Carlson's sectorial small-variable limit, Theorem 8.3-1, in regularized form.
--
--   The beta factors in Carlson's unregularized statement are absorbed by Gamma regularization;
--   the remaining shifted Gamma factor is displayed explicitly.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SmallVariable.lean#L204-L257
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SmallVariable.lean#L204-L257

module
public import Definitions.hex_8b.hex_39.Def_Carlson_R_IntegralEvaluation
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Definitions.hex_fa.hex_02.Def_Carlson_R_SmallVariable
set_option autoImplicit true
@[expose] public section
open Complex Filter ProbabilityTheory MeasureTheory
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.tendsto_regCarlsonRIntegral_update_zero
    [Nontrivial ι] (i : ι) {a a' : ℂ} {b z : ι → ℂ}
    (ha : 0 < a.re) (ha' : 0 < a'.re)
    (ha'i : 0 < (a' - b i).re) (hsum : a + a' = ∑ j, b j)
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    Tendsto (fun w => regCarlsonRIntegral (-a) b (Function.update z i w))
      (𝓝[≠] 0 ⊓ 𝓟 (carlsonSmallVariableSector 1 1))
      (𝓝 (Gamma (a' - b i) / Gamma a' *
        regCarlsonRIntegral (-a) (eraseCarlsonParameter i b)
          (eraseCarlsonVariable i z))) := by sorry
