-- Prove2me | Theorems.hex_9b.hex_a1.Thm_DirichletTransform_hasDerivAt_regCarlsonSIntegral_update
-- name    : DirichletTransform.hasDerivAt_regCarlsonSIntegral_update
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:56:53.795692+00:00
-- url     : https://prove2.me/theorems/9ba11d66-6f2c-451b-84b5-bda33947362d
-- title:
--   Dirichlet Transform: has Deriv At reg Carlson SIntegral update
-- statement:
--   Coordinate differentiation of the native regularized `S` integral.  This is the
--   specialization of Carlson's differentiation formula to the exponential kernel.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Basic.lean#L43-L51
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Basic.lean#L43-L51

module
public import Definitions.hex_3a.hex_81.Def_Dirichlet_Average_Associated_Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Definitions.hex_a0.hex_e9.Def_Carlson_S_Basic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.hasDerivAt_regCarlsonSIntegral_update
    {b z : ι → ℂ} (hb : b ∈ mvBetaConvergent) (i : ι) :
    HasDerivAt (fun w ↦ regCarlsonSIntegral b (Function.update z i w))
      (regDirichletIntegral b
        (fun u ↦ (u i : ℂ) * exp (carlsonAffineForm z u))) (z i) := by sorry
