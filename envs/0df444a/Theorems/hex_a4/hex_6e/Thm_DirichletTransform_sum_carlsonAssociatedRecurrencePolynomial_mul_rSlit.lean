-- Prove2me | Theorems.hex_a4.hex_6e.Thm_DirichletTransform_sum_carlsonAssociatedRecurrencePolynomial_mul_rSlit
-- name    : DirichletTransform.sum_carlsonAssociatedRecurrencePolynomial_mul_rSlit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:21:42.43158+00:00
-- url     : https://prove2.me/theorems/a46e25e7-7f8e-5a8e-93aa-d4caae40e1d6
-- title:
--   Dirichlet Transform: sum carlson Associated Recurrence Polynomial mul r Slit
-- statement:
--   Relation 8.4-1, with its polynomial coefficients, on the full slit domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitRecurrence.lean#L38-L44
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitRecurrence.lean#L38-L44

module
public import Definitions.hex_c8.hex_f1.Def_Carlson_R_ContinuedRecurrence
public import Definitions.hex_cc.hex_44.Def_Carlson_R_SlitContinuation
public import Mathlib.Analysis.Analytic.Polynomial
public import Definitions.hex_2d.hex_08.Def_Carlson_R_SlitRecurrence
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.sum_carlsonAssociatedRecurrencePolynomial_mul_rSlit [Nonempty ι]
    (a : ℂ) (b : ι → ℂ) {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) :
    ∑ n ∈ Finset.range (Fintype.card ι + 1),
      (carlsonAssociatedRecurrencePolynomial n a ((∑ i, b i) - a) b).eval z *
        regCarlsonRSlit (-a - n) b z = 0 := by sorry
