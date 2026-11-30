-- Prove2me | Theorems.hex_86.hex_6b.Thm_DirichletTransform_hasDerivAt_carlsonAssociatedRecurrenceKernel_ofReal
-- name    : DirichletTransform.hasDerivAt_carlsonAssociatedRecurrenceKernel_ofReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:43:45.215914+00:00
-- url     : https://prove2.me/theorems/866b8c67-2ae1-56a4-a575-308a233dd956
-- title:
--   Dirichlet Transform: has Deriv At carlson Associated Recurrence Kernel of Real
-- statement:
--   On the positive ray, the right-half-plane hypothesis supplies all branch
--   conditions required by the factored derivative formula.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/AssociatedRecurrence.lean#L186-L201
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/AssociatedRecurrence.lean#L186-L201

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

theorem DirichletTransform.hasDerivAt_carlsonAssociatedRecurrenceKernel_ofReal
    (a : ℂ) (b : ι → ℂ) {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun r : ℝ => carlsonAssociatedRecurrenceKernel a b z r)
      ((x : ℂ) ^ (a - 1) * (∏ i, (1 + (x : ℂ) * z i) ^ (-b i)) *
        (a * (∏ i, (1 + (x : ℂ) * z i)) + (x : ℂ) *
          ∑ i, (1 - b i) * z i * ∏ j ∈ Finset.univ.erase i, (1 + (x : ℂ) * z j))) x := by sorry
