-- Prove2me | Theorems.hex_bf.hex_0f.Thm_DirichletTransform_sum_carlsonPartialDeriv_regCarlsonRSlit
-- name    : DirichletTransform.sum_carlsonPartialDeriv_regCarlsonRSlit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:47:35.89203+00:00
-- url     : https://prove2.me/theorems/bf0fffc4-b337-56f9-9381-5e57761475d0
-- title:
--   Dirichlet Transform: sum carlson Partial Deriv reg Carlson RSlit
-- statement:
--   The translation differential identity of Theorem 5.9-2 on the full domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitDeriv.lean#L140-L144
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitDeriv.lean#L140-L144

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

theorem DirichletTransform.sum_carlsonPartialDeriv_regCarlsonRSlit (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) :
    ∑ i, carlsonPartialDeriv i (regCarlsonRSlit t b) z = t * regCarlsonRSlit (t - 1) b z := by sorry
