-- Prove2me | Theorems.hex_66.hex_9a.Thm_DirichletTransform_carlsonElementarySymmetric_generating_pderiv
-- name    : DirichletTransform.carlsonElementarySymmetric_generating_pderiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:07:33.221168+00:00
-- url     : https://prove2.me/theorems/669a0d83-15c7-5f7e-9d8f-2c319ebe597b
-- title:
--   Dirichlet Transform: carlson Elementary Symmetric generating pderiv
-- statement:
--   Differentiating the generating polynomial with respect to one Carlson variable.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Recurrence/Coefficients.lean#L52-L68
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Recurrence/Coefficients.lean#L52-L68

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

theorem DirichletTransform.carlsonElementarySymmetric_generating_pderiv (w : ℂ) (z : ι → ℂ) (i : ι) :
    w * (∏ j ∈ Finset.univ.erase i, (1 + w * z j)) =
      ∑ n ∈ Finset.range (Fintype.card ι + 1),
        w ^ n * (MvPolynomial.pderiv i (MvPolynomial.esymm ι ℂ n)).eval z := by sorry
