-- Prove2me | Theorems.hex_62.hex_aa.Thm_DirichletTransform_summable_norm_regCarlsonLContinued_series
-- name    : DirichletTransform.summable_norm_regCarlsonLContinued_series
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:14.87198+00:00
-- url     : https://prove2.me/theorems/62aa83a0-79a9-452a-9f2d-cdb8721e0864
-- title:
--   Dirichlet Transform: summable norm reg Carlson LContinued series
-- statement:
--   Absolute convergence of the continued L-expansion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Series.lean#L67-L71
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Series.lean#L67-L71

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_a0.hex_2e.Def_Carlson_RPolynomial_TaylorContinuation
public import Definitions.hex_10.hex_89.Def_Carlson_L_Series
set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.summable_norm_regCarlsonLContinued_series (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz1 : ‖fun i => z i - 1‖ < 1) :
    Summable (fun n => ‖carlsonLCoeff n t * regCarlsonR n (fun i => z i - 1) b‖) := by sorry
