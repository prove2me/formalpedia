-- Prove2me | Theorems.hex_9d.hex_ca.Thm_DirichletTransform_hasDerivAt_carlsonAssociatedRecurrenceKernel
-- name    : DirichletTransform.hasDerivAt_carlsonAssociatedRecurrenceKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:43:45.437654+00:00
-- url     : https://prove2.me/theorems/9dca2486-c927-5776-8d59-190004c94de9
-- title:
--   Dirichlet Transform: has Deriv At carlson Associated Recurrence Kernel
-- statement:
--   The derivative of the ray primitive, with all complex powers factored out.
--   The remaining factor is a polynomial in `w`; expanding it gives the elementary
--   symmetric coefficients of Carlson's recurrence.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/AssociatedRecurrence.lean#L127-L165
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/AssociatedRecurrence.lean#L127-L165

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

theorem DirichletTransform.hasDerivAt_carlsonAssociatedRecurrenceKernel
    (a : ℂ) (b z : ι → ℂ) {w : ℂ} (hw : w ∈ slitPlane)
    (hz : ∀ i, 1 + w * z i ∈ slitPlane) :
    HasDerivAt (carlsonAssociatedRecurrenceKernel a b z)
      (w ^ (a - 1) * (∏ i, (1 + w * z i) ^ (-b i)) *
        (a * (∏ i, (1 + w * z i)) + w *
          ∑ i, (1 - b i) * z i * ∏ j ∈ Finset.univ.erase i, (1 + w * z j))) w := by sorry
