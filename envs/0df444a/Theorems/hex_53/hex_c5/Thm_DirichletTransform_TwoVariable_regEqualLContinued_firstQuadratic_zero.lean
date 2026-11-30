-- Prove2me | Theorems.hex_53.hex_c5.Thm_DirichletTransform_TwoVariable_regEqualLContinued_firstQuadratic_zero
-- name    : DirichletTransform.TwoVariable.regEqualLContinued_firstQuadratic_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:11:40.068132+00:00
-- url     : https://prove2.me/theorems/53c5e852-95d6-54ac-a035-61e2cebb6058
-- title:
--   Two Variable: reg Equal LContinued first Quadratic zero
-- statement:
--   Carlson (1987), first identity (6.8), with no Dirichlet parameter exclusions.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L360-L365
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L360-L365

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

theorem DirichletTransform.TwoVariable.regEqualLContinued_firstQuadratic_zero (β x y : ℂ)
    (hz : FirstQuadraticDomain x y) :
    2 * regEqualLContinued 0 x y hz.1 β =
      regCarlsonLContinued 0 (pair (arithmeticMeanSq x y) (geometricMeanSq x y)) hz.2
        (pair β (1 / 2)) := by sorry
