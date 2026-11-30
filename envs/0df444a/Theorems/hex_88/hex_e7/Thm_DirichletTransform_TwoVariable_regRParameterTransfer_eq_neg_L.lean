-- Prove2me | Theorems.hex_88.hex_e7.Thm_DirichletTransform_TwoVariable_regRParameterTransfer_eq_neg_L
-- name    : DirichletTransform.TwoVariable.regRParameterTransfer_eq_neg_L
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:34:11.261173+00:00
-- url     : https://prove2.me/theorems/88e71a72-5c6e-5ace-91ee-679a80557bd3
-- title:
--   Two Variable: reg RParameter Transfer eq neg L
-- statement:
--   Carlson (1987), second form of (2.12), normalized at the last node.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L175-L195
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L175-L195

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

theorem DirichletTransform.TwoVariable.regRParameterTransfer_eq_neg_L (t u v x y : ℂ)
    (hz : pair x y ∈ carlsonRVariableDomain) :
    regRParameterTransfer t u v x y hz =
      -(y ^ t * regCarlsonLSlit (-u) (pair (-t) (u + v + t)) (pair (x / y) 1)) := by sorry
