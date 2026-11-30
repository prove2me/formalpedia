-- Prove2me | Theorems.hex_ca.hex_52.Thm_DirichletTransform_carlsonPartialDeriv_carlsonPartialDeriv_regCarlsonRSlit
-- name    : DirichletTransform.carlsonPartialDeriv_carlsonPartialDeriv_regCarlsonRSlit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:22:08.738867+00:00
-- url     : https://prove2.me/theorems/ca52ea55-84e7-56df-9967-544f3b432c62
-- title:
--   Dirichlet Transform: carlson Partial Deriv carlson Partial Deriv reg Carlson RSlit
-- statement:
--   Two successive node derivatives on the full slit domain. The shifted coefficient
--   also handles repeated indices, when it is `b i + 1` rather than `b i`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitDeriv.lean#L125-L137
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitDeriv.lean#L125-L137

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

theorem DirichletTransform.carlsonPartialDeriv_carlsonPartialDeriv_regCarlsonRSlit
    (t : ℂ) (b : ι → ℂ) {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) (i j : ι) :
    carlsonPartialDeriv i (carlsonPartialDeriv j (regCarlsonRSlit t b)) z =
      t * b j * ((t - 1) * addDirichletUnit b j i *
        regCarlsonRSlit (t - 2) (addDirichletUnit (addDirichletUnit b j) i) z) := by sorry
