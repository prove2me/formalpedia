-- Prove2me | Theorems.hex_bf.hex_3b.Thm_DirichletTransform_hasDerivAt_carlsonRecurrencePoint_eval
-- name    : DirichletTransform.hasDerivAt_carlsonRecurrencePoint_eval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:08:13.620983+00:00
-- url     : https://prove2.me/theorems/bf3b34cd-2cfa-4330-9198-bfd0eec5ba13
-- title:
--   Dirichlet Transform: has Deriv At carlson Recurrence Point eval
-- statement:
--   Formal differentiation supplies a polynomial coefficient derivative, including
--   at exceptional parameter values.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Recurrence/JointCoefficients.lean#L91-L103
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Recurrence/JointCoefficients.lean#L91-L103

module
public import Definitions.hex_ff.hex_cc.Def_Carlson_R_Recurrence_Coefficients
public import Definitions.hex_21.hex_c6.Def_SeveralComplexVariables_PolynomialDerivatives
public import Definitions.hex_95.hex_14.Def_Carlson_R_Recurrence_JointCoefficients
set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]

theorem DirichletTransform.hasDerivAt_carlsonRecurrencePoint_eval (p : MvPolynomial (Option (ι ⊕ ι)) ℂ)
    (a : ℂ) (b z : ι → ℂ) :
    HasDerivAt (fun s => p.eval (carlsonRecurrencePoint s b z))
      ((MvPolynomial.pderiv none p).eval (carlsonRecurrencePoint a b z)) a := by sorry
