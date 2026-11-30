-- Prove2me | Theorems.hex_6d.hex_01.Thm_DirichletTransform_sum_carlsonAssociatedRecurrenceCoeff_mul_rIntegral
-- name    : DirichletTransform.sum_carlsonAssociatedRecurrenceCoeff_mul_rIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:11.401532+00:00
-- url     : https://prove2.me/theorems/6d019137-c83d-52dc-96da-ff6120b0be8e
-- title:
--   Dirichlet Transform: sum carlson Associated Recurrence Coeff mul r Integral
-- statement:
--   Carlson's fixed-parameter recurrence, Relation 8.4-1, on the native domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/AssociatedRecurrence.lean#L378-L398
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/AssociatedRecurrence.lean#L378-L398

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

theorem DirichletTransform.sum_carlsonAssociatedRecurrenceCoeff_mul_rIntegral
    {a a' : ℂ} {b z : ι → ℂ}
    (hsum : a + a' = ∑ i, b i)
    (ha : a ≠ 0) (ha' : a' ≠ Fintype.card ι)
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    ∑ n ∈ Finset.range (Fintype.card ι + 1),
      carlsonAssociatedRecurrenceCoeff n a a' b z *
        carlsonRIntegral (-a - n) b z = 0 := by sorry
