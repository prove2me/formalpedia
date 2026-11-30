-- Prove2me | Theorems.hex_79.hex_52.Thm_DirichletTransform_tendsto_carlsonAssociatedRecurrenceKernel_atTop
-- name    : DirichletTransform.tendsto_carlsonAssociatedRecurrenceKernel_atTop
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:16.67138+00:00
-- url     : https://prove2.me/theorems/7952c187-fd43-4974-905d-c2ffecd1a9a9
-- title:
--   Dirichlet Transform: tendsto carlson Associated Recurrence Kernel at Top
-- statement:
--   The recurrence primitive vanishes at infinity under Carlson's upper strip bound.
--   Unlike the eventual R-function application, this needs no positivity assumption on `b`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/AssociatedRecurrence.lean#L205-L213
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/AssociatedRecurrence.lean#L205-L213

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

theorem DirichletTransform.tendsto_carlsonAssociatedRecurrenceKernel_atTop
    {a : ℂ} {b z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain)
    (ha' : (Fintype.card ι : ℝ) < ((∑ i, b i) - a).re) :
    Filter.Tendsto (fun x : ℝ => carlsonAssociatedRecurrenceKernel a b z x)
      Filter.atTop (nhds 0) := by sorry
