-- Prove2me | Theorems.hex_cd.hex_dc.Thm_DirichletTransform_regCarlsonRContinued_eq_sum_double_shift
-- name    : DirichletTransform.regCarlsonRContinued_eq_sum_double_shift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:12.195624+00:00
-- url     : https://prove2.me/theorems/cddc458b-0fa4-4640-9b49-a7a69ee042ae
-- title:
--   Dirichlet Transform: reg Carlson RContinued eq sum double shift
-- statement:
--   Carlson's recurrence 8.3(5), used to move both endpoint exponents into
--   their convergence half-planes. This regularized form has no denominators.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SmallVariable.lean#L271-L284
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SmallVariable.lean#L271-L284

module
public import Definitions.hex_8b.hex_39.Def_Carlson_R_IntegralEvaluation
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Definitions.hex_fa.hex_02.Def_Carlson_R_SmallVariable
set_option autoImplicit true
@[expose] public section
open Complex Filter ProbabilityTheory MeasureTheory
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonRContinued_eq_sum_double_shift (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) (i : ι) :
    regCarlsonRContinued t z hz b =
      ∑ j, addDirichletUnit b i j * (((∑ k, b k) + t) * z j - t * z i) *
        regCarlsonRContinued (t - 1) z hz (addDirichletUnit (addDirichletUnit b i) j) := by sorry
