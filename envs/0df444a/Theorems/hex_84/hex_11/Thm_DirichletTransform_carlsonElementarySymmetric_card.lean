-- Prove2me | Theorems.hex_84.hex_11.Thm_DirichletTransform_carlsonElementarySymmetric_card
-- name    : DirichletTransform.carlsonElementarySymmetric_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:12.361044+00:00
-- url     : https://prove2.me/theorems/8411b288-1055-4b8b-82f1-5ce248409af2
-- title:
--   Dirichlet Transform: carlson Elementary Symmetric card
-- statement:
--   The top elementary symmetric polynomial is the product of all variables.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Recurrence/Coefficients.lean#L119-L122
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Recurrence/Coefficients.lean#L119-L122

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

theorem DirichletTransform.carlsonElementarySymmetric_card (z : ι → ℂ) :
    carlsonElementarySymmetric (Fintype.card ι) z = ∏ i, z i := by sorry
