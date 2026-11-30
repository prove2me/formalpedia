-- Prove2me | Theorems.hex_d1.hex_ba.Thm_DirichletTransform_hasSumLocallyUniformlyOn_regCarlsonTaylorSeries_joint
-- name    : DirichletTransform.hasSumLocallyUniformlyOn_regCarlsonTaylorSeries_joint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:56:10.298055+00:00
-- url     : https://prove2.me/theorems/d1ba1466-fda5-52fb-ae20-c3bca7550480
-- title:
--   Dirichlet Transform: has Sum Locally Uniformly On reg Carlson Taylor Series joint
-- statement:
--   The Taylor series converges locally uniformly jointly in parameters and nodes
--   on the full scalar holomorphy disk. The two coordinate blocks are encoded by `Sum`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/TaylorContinuation.lean#L181-L206
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/TaylorContinuation.lean#L181-L206

module
public import Definitions.hex_29.hex_8e.Def_Carlson_RPolynomial_PowerSeries
public import Definitions.hex_e4.hex_a2.Def_Carlson_RPolynomial_SharpEstimates
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.Analysis.Complex.TaylorSeries
public import Definitions.hex_a0.hex_2e.Def_Carlson_RPolynomial_TaylorContinuation
set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical Topology NNReal ENNReal
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.hasSumLocallyUniformlyOn_regCarlsonTaylorSeries_joint {A : ℂ} {R : ℝ}
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.ball A R)) :
    HasSumLocallyUniformlyOn
      (fun (n : ℕ) (p : Sum ι ι → ℂ) => (iteratedDeriv n f A / n.factorial) *
        regCarlsonR n (fun i => p (.inr i) - A) (fun i => p (.inl i)))
      (fun p => regCarlsonTaylorSeries A (fun n => iteratedDeriv n f A / n.factorial)
        (fun i => p (.inr i)) (fun i => p (.inl i)))
      {p : Sum ι ι → ℂ | ‖fun i => p (.inr i) - A‖ < R} := by sorry
