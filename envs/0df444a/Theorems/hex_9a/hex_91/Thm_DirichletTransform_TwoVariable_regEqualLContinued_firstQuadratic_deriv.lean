-- Prove2me | Theorems.hex_9a.hex_91.Thm_DirichletTransform_TwoVariable_regEqualLContinued_firstQuadratic_deriv
-- name    : DirichletTransform.TwoVariable.regEqualLContinued_firstQuadratic_deriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:34:09.153261+00:00
-- url     : https://prove2.me/theorems/9a91857f-2001-516a-970f-97ec10ed758b
-- title:
--   Two Variable: reg Equal LContinued first Quadratic deriv
-- statement:
--   First quadratic identity with the full parameter-derivative correction.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L241-L258
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L241-L258

module
public import Definitions.hex_53.hex_1c.Def_Carlson_TwoVariable_EqualParameter
public import Definitions.hex_e6.hex_00.Def_Carlson_TwoVariable_ParameterSymmetry
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_9c.hex_c7.Def_Carlson_TwoVariable_LQuadratic
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.regEqualLContinued_firstQuadratic_deriv (t β x y : ℂ)
    (hz : FirstQuadraticDomain x y) :
    2 * regEqualLContinued (2 * t) x y hz.1 β =
      regCarlsonLContinued t (pair (arithmeticMeanSq x y) (geometricMeanSq x y)) hz.2
        (pair (β + t) (1 / 2 - t)) +
      regRParameterTransfer t (β + t) (1 / 2 - t)
        (arithmeticMeanSq x y) (geometricMeanSq x y) hz.2 := by sorry
