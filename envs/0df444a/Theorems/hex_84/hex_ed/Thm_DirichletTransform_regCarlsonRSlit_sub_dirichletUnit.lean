-- Prove2me | Theorems.hex_84.hex_ed.Thm_DirichletTransform_regCarlsonRSlit_sub_dirichletUnit
-- name    : DirichletTransform.regCarlsonRSlit_sub_dirichletUnit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:41:17.469714+00:00
-- url     : https://prove2.me/theorems/84ede043-341b-5e9a-b9c5-52d85db4accd
-- title:
--   Dirichlet Transform: reg Carlson RSlit sub dirichlet Unit
-- statement:
--   Parameter lowering without dividing by the total parameter minus one.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitRelations.lean#L37-L53
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitRelations.lean#L37-L53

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

theorem DirichletTransform.regCarlsonRSlit_sub_dirichletUnit (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) (i : ι) :
    regCarlsonRSlit t (b - Pi.single i 1) z =
      ((∑ j, b j) + t - 1) * regCarlsonRSlit t b z -
        t * z i * regCarlsonRSlit (t - 1) b z := by sorry
