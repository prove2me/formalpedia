-- Prove2me | Theorems.hex_8c.hex_07.Thm_DirichletTransform_TwoVariable_hasDerivAt_regEqualRContinued_L
-- name    : DirichletTransform.TwoVariable.hasDerivAt_regEqualRContinued_L
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:09:46.914309+00:00
-- url     : https://prove2.me/theorems/8c0702ef-cf83-5b1e-805b-7733ad50fe3b
-- title:
--   Two Variable: has Deriv At reg Equal RContinued L
-- statement:
--   The Two Variable construction uses the has Deriv At reg Equal RContinued L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L34-L38
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L34-L38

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

theorem DirichletTransform.TwoVariable.hasDerivAt_regEqualRContinued_L (t β x y : ℂ)
    (hz : pair x y ∈ carlsonRVariableDomain) :
    HasDerivAt (fun s => regEqualRContinued s x y hz β)
      (regEqualLContinued t x y hz β) t := by sorry
