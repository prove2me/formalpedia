-- Prove2me | Theorems.hex_75.hex_55.Thm_DirichletTransform_sum_carlsonAssociatedRecurrencePolynomial_mul_rIntegral
-- name    : DirichletTransform.sum_carlsonAssociatedRecurrencePolynomial_mul_rIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:10:45.750272+00:00
-- url     : https://prove2.me/theorems/75555071-b978-59d0-a42b-db091b1c56ca
-- title:
--   Dirichlet Transform: sum carlson Associated Recurrence Polynomial mul r Integral
-- statement:
--   Polynomial form of Relation 8.4-1, including the removable-singularity values
--   `a = 0` and `a' = card ι`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/AssociatedRecurrence.lean#L355-L375
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/AssociatedRecurrence.lean#L355-L375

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

theorem DirichletTransform.sum_carlsonAssociatedRecurrencePolynomial_mul_rIntegral [Nonempty ι]
    (a : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    ∑ n ∈ Finset.range (Fintype.card ι + 1),
      (carlsonAssociatedRecurrencePolynomial n a ((∑ i, b i) - a) b).eval z *
        carlsonRIntegral (-a - n) b z = 0 := by sorry
