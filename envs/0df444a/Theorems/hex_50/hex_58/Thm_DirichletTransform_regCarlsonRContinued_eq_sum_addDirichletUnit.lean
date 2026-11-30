-- Prove2me | Theorems.hex_50.hex_58.Thm_DirichletTransform_regCarlsonRContinued_eq_sum_addDirichletUnit
-- name    : DirichletTransform.regCarlsonRContinued_eq_sum_addDirichletUnit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:24:29.925898+00:00
-- url     : https://prove2.me/theorems/50580229-c656-5a89-b595-4c7c97ee18e8
-- title:
--   Dirichlet Transform: reg Carlson RContinued eq sum add Dirichlet Unit
-- statement:
--   The first associated relation holds for the continued function at every complex
--   Dirichlet parameter, including points outside the native convergence region.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Relations.lean#L247-L263
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Relations.lean#L247-L263

module
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Definitions.hex_30.hex_c7.Def_Dirichlet_Average_Associated
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonRContinued_eq_sum_addDirichletUnit (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) :
    regCarlsonRContinued t z hz b =
      ∑ i, b i * regCarlsonRContinued t z hz (addDirichletUnit b i) := by sorry
