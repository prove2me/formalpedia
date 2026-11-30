-- Prove2me | Theorems.hex_a4.hex_8a.Thm_DirichletTransform_TwoVariable_regRParameterTransfer_eq_L
-- name    : DirichletTransform.TwoVariable.regRParameterTransfer_eq_L
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:07:25.29055+00:00
-- url     : https://prove2.me/theorems/a48a2679-20ca-5bb6-a536-4a146827593e
-- title:
--   Two Variable: reg RParameter Transfer eq L
-- statement:
--   Carlson (1987), (2.12), normalized at the first node. The ratio may lie outside
--   the right half-plane, so the transformed L-function uses its slit continuation.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L152-L172
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L152-L172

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

theorem DirichletTransform.TwoVariable.regRParameterTransfer_eq_L (t u v x y : ℂ)
    (hz : pair x y ∈ carlsonRVariableDomain) :
    regRParameterTransfer t u v x y hz =
      x ^ t * regCarlsonLSlit (-v) (pair (u + v + t) (-t)) (pair 1 (y / x)) := by sorry
