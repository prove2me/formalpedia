-- Prove2me | Theorems.hex_b7.hex_98.Thm_DirichletTransform_regCarlsonRContinued_eq_addDirichletUnit
-- name    : DirichletTransform.regCarlsonRContinued_eq_addDirichletUnit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:19:44.265513+00:00
-- url     : https://prove2.me/theorems/b798b2a8-6d7d-51a6-9b98-8859bab932c6
-- title:
--   Dirichlet Transform: reg Carlson RContinued eq add Dirichlet Unit
-- statement:
--   Carlson's third associated relation holds everywhere in the Dirichlet parameters
--   after regularization; no division by the total parameter or by the exponent is needed.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Relations.lean#L286-L307
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Relations.lean#L286-L307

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

theorem DirichletTransform.regCarlsonRContinued_eq_addDirichletUnit (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) (i : ι) :
    regCarlsonRContinued t z hz b =
      ((∑ j, b j) + t) * regCarlsonRContinued t z hz (addDirichletUnit b i) -
        t * z i * regCarlsonRContinued (t - 1) z hz (addDirichletUnit b i) := by sorry
