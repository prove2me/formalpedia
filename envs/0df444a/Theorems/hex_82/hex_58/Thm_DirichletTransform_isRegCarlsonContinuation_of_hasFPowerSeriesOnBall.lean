-- Prove2me | Theorems.hex_82.hex_58.Thm_DirichletTransform_isRegCarlsonContinuation_of_hasFPowerSeriesOnBall
-- name    : DirichletTransform.isRegCarlsonContinuation_of_hasFPowerSeriesOnBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:53:24.117518+00:00
-- url     : https://prove2.me/theorems/82581969-f743-42fb-9176-d3a9803ea533
-- title:
--   Dirichlet Transform: is Reg Carlson Continuation of has FPower Series On Ball
-- statement:
--   Scalar power-series data suffice for Carlson's continuation on the full disk;
--   no separate domination hypothesis is needed.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/TaylorContinuation.lean#L70-L98
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/TaylorContinuation.lean#L70-L98

module
public import Definitions.hex_29.hex_8e.Def_Carlson_RPolynomial_PowerSeries
public import Definitions.hex_e4.hex_a2.Def_Carlson_RPolynomial_SharpEstimates
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.Analysis.Complex.TaylorSeries
public import Definitions.hex_a0.hex_2e.Def_Carlson_RPolynomial_TaylorContinuation
set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical Topology NNReal ENNReal
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.isRegCarlsonContinuation_of_hasFPowerSeriesOnBall
    {A : ℂ} {a : ℕ → ℂ} {f : ℂ → ℂ} {R : ℝ≥0}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) A R)
    {z : ι → ℂ} (hz : ‖fun i => z i - A‖ < R) :
    IsRegCarlsonContinuation f z (regCarlsonTaylorSeries A a z) := by sorry
