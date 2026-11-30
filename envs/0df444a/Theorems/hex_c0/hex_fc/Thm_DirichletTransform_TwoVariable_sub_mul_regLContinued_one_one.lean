-- Prove2me | Theorems.hex_c0.hex_fc.Thm_DirichletTransform_TwoVariable_sub_mul_regLContinued_one_one
-- name    : DirichletTransform.TwoVariable.sub_mul_regLContinued_one_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:45:41.399108+00:00
-- url     : https://prove2.me/theorems/c0fcc7c0-2370-5d2c-b875-2f5614f70e58
-- title:
--   Two Variable: sub mul reg LContinued one one
-- statement:
--   The uniform two-node reduction underlying (8.5), stated without division.
--   At `t = -1` it reduces to the logarithmic R-identity, so the separate formula
--   `regLContinued_neg_one_one_one` is needed to evaluate L there.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/L.lean#L118-L129
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/L.lean#L118-L129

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

theorem DirichletTransform.TwoVariable.sub_mul_regLContinued_one_one (t x y : ℂ)
    (hz : pair x y ∈ carlsonRVariableDomain) :
    (x - y) * ((t + 1) * regLContinued t 1 1 x y hz +
      regCarlsonRContinued t (pair x y) hz (pair 1 1)) =
        x ^ (t + 1) * log x - y ^ (t + 1) * log y := by sorry
