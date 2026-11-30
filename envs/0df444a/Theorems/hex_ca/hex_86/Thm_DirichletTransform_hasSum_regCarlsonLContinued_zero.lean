-- Prove2me | Theorems.hex_ca.hex_86.Thm_DirichletTransform_hasSum_regCarlsonLContinued_zero
-- name    : DirichletTransform.hasSum_regCarlsonLContinued_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:23.185306+00:00
-- url     : https://prove2.me/theorems/ca86a86f-1629-58fe-ba7a-212088a0452a
-- title:
--   Dirichlet Transform: has Sum reg Carlson LContinued zero
-- statement:
--   Equation (5.8), with the sign absorbed into the coefficients of `z - 1`.
--   The `n = 0` term is zero by totalized division.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Series.lean#L86-L91
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Series.lean#L86-L91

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

theorem DirichletTransform.hasSum_regCarlsonLContinued_zero (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain)
    (hz1 : ‖fun i => z i - 1‖ < 1) :
    HasSum (fun n => (-(-1 : ℂ) ^ n / n) * regCarlsonR n (fun i => z i - 1) b)
      (regCarlsonLContinued 0 z hz b) := by sorry
