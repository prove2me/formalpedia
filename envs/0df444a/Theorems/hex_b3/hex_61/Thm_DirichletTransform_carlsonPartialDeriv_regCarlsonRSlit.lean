-- Prove2me | Theorems.hex_b3.hex_61.Thm_DirichletTransform_carlsonPartialDeriv_regCarlsonRSlit
-- name    : DirichletTransform.carlsonPartialDeriv_regCarlsonRSlit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:03:02.035984+00:00
-- url     : https://prove2.me/theorems/b361be1e-0f96-5688-8d76-c51277d9b634
-- title:
--   Dirichlet Transform: carlson Partial Deriv reg Carlson RSlit
-- statement:
--   Relation 5.9-6(9), continued to all complex parameters and slit-plane nodes.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitDeriv.lean#L102-L112
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitDeriv.lean#L102-L112

module
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_f9.hex_17.Def_Carlson_R_SlitRelations
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_09.hex_02.Def_Carlson_R_SlitDeriv
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonPartialDeriv_regCarlsonRSlit (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) (i : ι) :
    carlsonPartialDeriv i (regCarlsonRSlit t b) z =
      t * b i * regCarlsonRSlit (t - 1) (addDirichletUnit b i) z := by sorry
