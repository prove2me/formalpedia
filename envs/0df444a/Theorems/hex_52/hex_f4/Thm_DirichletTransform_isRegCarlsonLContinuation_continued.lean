-- Prove2me | Theorems.hex_52.hex_f4.Thm_DirichletTransform_isRegCarlsonLContinuation_continued
-- name    : DirichletTransform.isRegCarlsonLContinuation_continued
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:39:29.227813+00:00
-- url     : https://prove2.me/theorems/52f47c5e-41eb-4043-a983-4f77ccac5193
-- title:
--   Dirichlet Transform: is Reg Carlson LContinuation continued
-- statement:
--   L satisfies the existing general Dirichlet-continuation specification.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Continuation.lean#L92-L96
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Continuation.lean#L92-L96

module
public import Definitions.hex_96.hex_92.Def_Carlson_L_Basic
public import Definitions.hex_67.hex_14.Def_Carlson_R_JointParameter
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.isRegCarlsonLContinuation_continued (t : ℂ) {z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) :
    IsRegCarlsonContinuation (carlsonLKernel t) z (regCarlsonLContinued t z hz) := by sorry
