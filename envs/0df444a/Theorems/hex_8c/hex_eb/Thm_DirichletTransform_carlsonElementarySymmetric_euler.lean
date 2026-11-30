-- Prove2me | Theorems.hex_8c.hex_eb.Thm_DirichletTransform_carlsonElementarySymmetric_euler
-- name    : DirichletTransform.carlsonElementarySymmetric_euler
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:07:32.034816+00:00
-- url     : https://prove2.me/theorems/8ceb0918-864a-4ec1-acb6-82949378e61c
-- title:
--   Dirichlet Transform: carlson Elementary Symmetric euler
-- statement:
--   Euler's identity for an elementary symmetric polynomial.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Recurrence/Coefficients.lean#L38-L49
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Recurrence/Coefficients.lean#L38-L49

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

theorem DirichletTransform.carlsonElementarySymmetric_euler (n : ℕ) (z : ι → ℂ) :
    ∑ i, z i * (MvPolynomial.pderiv i (MvPolynomial.esymm ι ℂ n)).eval z =
      n * carlsonElementarySymmetric n z := by sorry
