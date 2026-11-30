-- Prove2me | Theorems.hex_9d.hex_ac.Thm_DirichletTransform_TwoVariable_arithmeticMeanSq_comm
-- name    : DirichletTransform.TwoVariable.arithmeticMeanSq_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:17:23.002648+00:00
-- url     : https://prove2.me/theorems/9dac729f-c784-5d84-b086-60e6e377c22d
-- title:
--   Two Variable: arithmetic Mean Sq comm
-- statement:
--   The arithmetic mean is symmetric in its arguments.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/Quadratic/Geometry.lean#L22-L23
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/Quadratic/Geometry.lean#L22-L23

module
public import Definitions.hex_7e.hex_18.Def_Carlson_TwoVariable_Basic
public import Definitions.hex_90.hex_43.Def_Carlson_R_Basic
public import Definitions.hex_d0.hex_0e.Def_Carlson_TwoVariable_Quadratic_Geometry
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.arithmeticMeanSq_comm (x y : ℂ) : arithmeticMeanSq x y = arithmeticMeanSq y x := by sorry
