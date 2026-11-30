-- Prove2me | Theorems.hex_a2.hex_6f.Thm_DirichletTransform_regCarlsonRSlit_tangent
-- name    : DirichletTransform.regCarlsonRSlit_tangent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:43:12.361427+00:00
-- url     : https://prove2.me/theorems/a26fb31c-6db2-573b-8319-a34bca76c4eb
-- title:
--   Dirichlet Transform: reg Carlson RSlit tangent
-- statement:
--   The parameter-raised tangential relation on the full slit domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitRelations.lean#L66-L84
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitRelations.lean#L66-L84

module
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_f9.hex_17.Def_Carlson_R_SlitRelations
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonRSlit_tangent (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) (i j : ι) :
    (z i - z j) * (t *
      regCarlsonRSlit (t - 1) (addDirichletUnit (addDirichletUnit b j) i) z) =
      regCarlsonRSlit t (addDirichletUnit b i) z -
        regCarlsonRSlit t (addDirichletUnit b j) z := by sorry
