-- Prove2me | Theorems.hex_9d.hex_24.Thm_DirichletTransform_TwoVariable_equalLContinued_firstQuadratic
-- name    : DirichletTransform.TwoVariable.equalLContinued_firstQuadratic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:10:18.365944+00:00
-- url     : https://prove2.me/theorems/9d24a93a-dc61-5e76-9d53-fa46a8e4ca6f
-- title:
--   Two Variable: equal LContinued first Quadratic
-- statement:
--   The first quadratic transformation in ordinary normalization. Its finite-function
--   interpretation uses Carlson's domain `IsCarlsonGammaRegular (β + 1/2)`; the algebraic
--   identity also holds for the totalized values at genuine poles.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L313-L326
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L313-L326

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

theorem DirichletTransform.TwoVariable.equalLContinued_firstQuadratic (t β x y : ℂ)
    (hz : FirstQuadraticDomain x y) :
    2 * equalLContinued (2 * t) x y hz.1 β =
      carlsonLSlit t (pair (β + t) (1 / 2 - t))
        (pair (arithmeticMeanSq x y) (geometricMeanSq x y)) -
      geometricMeanSq x y ^ t * carlsonLSlit (-(β + t))
        (pair (-t) (β + 1 / 2 + t))
        (pair (arithmeticMeanSq x y / geometricMeanSq x y) 1) := by sorry
