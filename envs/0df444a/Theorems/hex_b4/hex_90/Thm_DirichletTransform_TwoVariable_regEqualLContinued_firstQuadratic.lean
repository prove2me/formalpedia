-- Prove2me | Theorems.hex_b4.hex_90.Thm_DirichletTransform_TwoVariable_regEqualLContinued_firstQuadratic
-- name    : DirichletTransform.TwoVariable.regEqualLContinued_firstQuadratic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:34:33.815325+00:00
-- url     : https://prove2.me/theorems/b4902d75-3021-5e1e-8178-41edc3b810f0
-- title:
--   Two Variable: reg Equal LContinued first Quadratic
-- statement:
--   Carlson (1987), (6.4), for all complex parameters, retaining removable values.
--   The second L-term is evaluated at the slit-plane ratio `A / G`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L280-L292
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L280-L292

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

theorem DirichletTransform.TwoVariable.regEqualLContinued_firstQuadratic (t β x y : ℂ)
    (hz : FirstQuadraticDomain x y) :
    2 * regEqualLContinued (2 * t) x y hz.1 β =
      regCarlsonLSlit t (pair (β + t) (1 / 2 - t))
        (pair (arithmeticMeanSq x y) (geometricMeanSq x y)) -
      geometricMeanSq x y ^ t * regCarlsonLSlit (-(β + t))
        (pair (-t) (β + 1 / 2 + t))
        (pair (arithmeticMeanSq x y / geometricMeanSq x y) 1) := by sorry
