-- Prove2me | Theorems.hex_c2.hex_a3.Thm_DirichletTransform_regCarlsonRSlit_tangent_sub
-- name    : DirichletTransform.regCarlsonRSlit_tangent_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:41:16.574197+00:00
-- url     : https://prove2.me/theorems/c2a3b104-1fc5-590f-8e10-fc71bb11486d
-- title:
--   Dirichlet Transform: reg Carlson RSlit tangent sub
-- statement:
--   The backward-shift tangential relation, including equal indices and coincident nodes.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitRelations.lean#L56-L63
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitRelations.lean#L56-L63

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

theorem DirichletTransform.regCarlsonRSlit_tangent_sub (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) (i j : ι) :
    (z i - z j) * (t * regCarlsonRSlit (t - 1) b z) =
      regCarlsonRSlit t (b - Pi.single j 1) z -
        regCarlsonRSlit t (b - Pi.single i 1) z := by sorry
