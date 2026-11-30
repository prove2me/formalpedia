-- Prove2me | Theorems.hex_70.hex_e0.Thm_DirichletTransform_tendsto_carlsonAssociatedRecurrenceKernel_zero
-- name    : DirichletTransform.tendsto_carlsonAssociatedRecurrenceKernel_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:54:47.28204+00:00
-- url     : https://prove2.me/theorems/70e07c07-daf1-5076-ad45-408d808df8f2
-- title:
--   Dirichlet Transform: tendsto carlson Associated Recurrence Kernel zero
-- statement:
--   The left endpoint of the ray primitive vanishes whenever the first Mellin
--   exponent has positive real part. No condition on the other parameters is needed here.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/AssociatedRecurrence.lean#L169-L182
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/AssociatedRecurrence.lean#L169-L182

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

theorem DirichletTransform.tendsto_carlsonAssociatedRecurrenceKernel_zero
    {a : ℂ} (ha : 0 < a.re) (b z : ι → ℂ) :
    Filter.Tendsto (carlsonAssociatedRecurrenceKernel a b z) (nhds 0) (nhds 0) := by sorry
