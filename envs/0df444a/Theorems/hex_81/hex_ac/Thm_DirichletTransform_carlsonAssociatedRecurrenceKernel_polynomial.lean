-- Prove2me | Theorems.hex_81.hex_ac.Thm_DirichletTransform_carlsonAssociatedRecurrenceKernel_polynomial
-- name    : DirichletTransform.carlsonAssociatedRecurrenceKernel_polynomial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:07:41.617673+00:00
-- url     : https://prove2.me/theorems/81acaa05-13e7-492d-9a05-f3296cf12bd1
-- title:
--   Dirichlet Transform: carlson Associated Recurrence Kernel polynomial
-- statement:
--   The polynomial factor in the differentiated ray kernel, expanded as in (8.4-6).
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Recurrence/Coefficients.lean#L71-L104
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Recurrence/Coefficients.lean#L71-L104

module
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Analysis.Analytic.Polynomial
public import Definitions.hex_ff.hex_cc.Def_Carlson_R_Recurrence_Coefficients
set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonAssociatedRecurrenceKernel_polynomial (a w : ℂ) (b z : ι → ℂ) :
    a * (∏ i, (1 + w * z i)) + w *
        ∑ i, (1 - b i) * z i * ∏ j ∈ Finset.univ.erase i, (1 + w * z j) =
      ∑ n ∈ Finset.range (Fintype.card ι + 1), w ^ n *
        ((a + n) * carlsonElementarySymmetric n z -
          ∑ i, b i * z i * (MvPolynomial.pderiv i (MvPolynomial.esymm ι ℂ n)).eval z) := by sorry
