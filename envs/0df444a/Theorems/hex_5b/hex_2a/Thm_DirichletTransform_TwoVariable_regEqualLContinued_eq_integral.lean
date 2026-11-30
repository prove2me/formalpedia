-- Prove2me | Theorems.hex_5b.hex_2a.Thm_DirichletTransform_TwoVariable_regEqualLContinued_eq_integral
-- name    : DirichletTransform.TwoVariable.regEqualLContinued_eq_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:29:32.775848+00:00
-- url     : https://prove2.me/theorems/5b2ae3b5-309c-54c3-a202-0ae43969ea66
-- title:
--   Two Variable: reg Equal LContinued eq integral
-- statement:
--   Agreement with the Gamma-normalized native L-integral on convergent parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L103-L114
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L103-L114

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

theorem DirichletTransform.TwoVariable.regEqualLContinued_eq_integral (t β x y : ℂ)
    (hz : pair x y ∈ carlsonRVariableDomain) (hβ : 0 < β.re) :
    regEqualLContinued t x y hz β =
      carlsonLIntegral t (pair β β) (pair x y) / Gamma (β + 1 / 2) := by sorry
