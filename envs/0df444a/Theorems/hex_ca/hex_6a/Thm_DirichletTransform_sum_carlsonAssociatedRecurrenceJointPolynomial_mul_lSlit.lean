-- Prove2me | Theorems.hex_ca.hex_6a.Thm_DirichletTransform_sum_carlsonAssociatedRecurrenceJointPolynomial_mul_lSlit
-- name    : DirichletTransform.sum_carlsonAssociatedRecurrenceJointPolynomial_mul_lSlit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:42:13.386922+00:00
-- url     : https://prove2.me/theorems/ca6abfd1-f612-536d-b1c4-06a6419c0e16
-- title:
--   Dirichlet Transform: sum carlson Associated Recurrence Joint Polynomial mul l Slit
-- statement:
--   The L homogeneity recurrence, with explicit polynomial R-correction terms,
--   valid for all complex parameters and all slit-plane nodes, including an empty index type.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/JointRecurrence.lean#L54-L66
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/JointRecurrence.lean#L54-L66

module
public import Definitions.hex_76.hex_02.Def_Carlson_R_JointRecurrence
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_22.hex_fb.Def_Carlson_L_JointRecurrence
set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.sum_carlsonAssociatedRecurrenceJointPolynomial_mul_lSlit
    (a : ℂ) (b : ι → ℂ) {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) :
    ∑ n ∈ Finset.range (Fintype.card ι + 1),
      (carlsonAssociatedRecurrenceJointPolynomial n).eval (carlsonRecurrencePoint a b z) *
        regCarlsonLSlit (-a - n) b z =
      ∑ n ∈ Finset.range (Fintype.card ι + 1),
        (MvPolynomial.pderiv none (carlsonAssociatedRecurrenceJointPolynomial n)).eval
          (carlsonRecurrencePoint a b z) * regCarlsonRSlit (-a - n) b z := by sorry
