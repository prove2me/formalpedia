-- Prove2me | Theorems.hex_65.hex_fa.Thm_DirichletTransform_carlsonAssociatedRecurrenceResidual_eq_zero_in_strip
-- name    : DirichletTransform.carlsonAssociatedRecurrenceResidual_eq_zero_in_strip
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:44:25.39391+00:00
-- url     : https://prove2.me/theorems/65fa207c-c672-5997-a271-1e7edc04b24b
-- title:
--   Dirichlet Transform: carlson Associated Recurrence Residual eq zero in strip
-- statement:
--   The recurrence residual vanishes in the absolutely convergent single-integral strip.
--   Combine the ray integration-by-parts identity with the elementary-symmetric expansion
--   in Carlson's (8.4-5)–(8.4-7), Exercise 6.8-8, and beta/Gamma normalization.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/AssociatedRecurrence.lean#L299-L342
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/AssociatedRecurrence.lean#L299-L342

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

theorem DirichletTransform.carlsonAssociatedRecurrenceResidual_eq_zero_in_strip [Nonempty ι]
    {a : ℂ} {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain)
    (ha : 0 < a.re)
    (ha' : (Fintype.card ι : ℝ) < ((∑ i, b i) - a).re) :
    carlsonAssociatedRecurrenceResidual a b z = 0 := by sorry
