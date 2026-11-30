-- Prove2me | Theorems.hex_59.hex_cf.Thm_DirichletTransform_TwoVariable_regCarlsonLSlit_pair_contiguous
-- name    : DirichletTransform.TwoVariable.regCarlsonLSlit_pair_contiguous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:46:03.298219+00:00
-- url     : https://prove2.me/theorems/59cf70e3-8a8d-5929-b314-13e9a56d8270
-- title:
--   Two Variable: reg Carlson LSlit pair contiguous
-- statement:
--   Carlson (1987), (3.9), in a division-free regularized form. The identity is
--   valid at coincident nodes and at every complex Dirichlet parameter.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/L.lean#L133-L144
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/L.lean#L133-L144

module
public import Definitions.hex_7e.hex_18.Def_Carlson_TwoVariable_Basic
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_e7.hex_10.Def_Carlson_L_Properties
public import Definitions.hex_60.hex_72.Def_Carlson_L_SlitRelations
public import Definitions.hex_ba.hex_c1.Def_Dirichlet_Average_NewtonTaylor
public import Definitions.hex_cd.hex_ca.Def_Dirichlet_Average_Bridge
public import Definitions.hex_11.hex_f5.Def_Carlson_TwoVariable_L
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.regCarlsonLSlit_pair_contiguous (t u v : ℂ) {x y : ℂ}
    (hz : pair x y ∈ carlsonRSlitDomain) :
    u * (y - x) * regCarlsonLSlit t (pair (u + 1) v) (pair x y) =
      y * regCarlsonLSlit t (pair u v) (pair x y) -
        regCarlsonLSlit (t + 1) (pair u v) (pair x y) := by sorry
