-- Prove2me | Theorems.hex_d8.hex_b8.Thm_DirichletTransform_carlsonElementarySymmetric_generating_polynomial
-- name    : DirichletTransform.carlsonElementarySymmetric_generating_polynomial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:38.517571+00:00
-- url     : https://prove2.me/theorems/d8b84652-6a16-4664-a26a-c217e0128eea
-- title:
--   Dirichlet Transform: carlson Elementary Symmetric generating polynomial
-- statement:
--   The finite generating polynomial for the elementary symmetric coefficients.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Recurrence/Coefficients.lean#L24-L35
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Recurrence/Coefficients.lean#L24-L35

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

theorem DirichletTransform.carlsonElementarySymmetric_generating_polynomial (w : ℂ) :
    (∏ i : ι, (1 + MvPolynomial.C w * MvPolynomial.X i)) =
      ∑ n ∈ Finset.range (Fintype.card ι + 1),
        MvPolynomial.C (w ^ n) * MvPolynomial.esymm ι ℂ n := by sorry
