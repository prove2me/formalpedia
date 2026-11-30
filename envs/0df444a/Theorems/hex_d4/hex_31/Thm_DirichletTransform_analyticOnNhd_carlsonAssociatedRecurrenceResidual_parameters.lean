-- Prove2me | Theorems.hex_d4.hex_31.Thm_DirichletTransform_analyticOnNhd_carlsonAssociatedRecurrenceResidual_parameters
-- name    : DirichletTransform.analyticOnNhd_carlsonAssociatedRecurrenceResidual_parameters
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:41:50.984096+00:00
-- url     : https://prove2.me/theorems/d431b997-cfb1-5182-948e-27309ce7b2fd
-- title:
--   Dirichlet Transform: analytic On Nhd carlson Associated Recurrence Residual parameters
-- statement:
--   The same residual is analytic in the Dirichlet parameters on their native domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/AssociatedRecurrence.lean#L54-L71
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/AssociatedRecurrence.lean#L54-L71

module
public import Definitions.hex_ff.hex_cc.Def_Carlson_R_Recurrence_Coefficients
public import Definitions.hex_80.hex_13.Def_Carlson_R_RayKernel
public import Definitions.hex_f0.hex_b8.Def_Carlson_R_Exponent
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Definitions.hex_3f.hex_97.Def_Carlson_R_AssociatedRecurrence
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticOnNhd_carlsonAssociatedRecurrenceResidual_parameters (a : ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) :
    AnalyticOnNhd ℂ (fun b ↦ carlsonAssociatedRecurrenceResidual a b z) mvBetaConvergent := by sorry
