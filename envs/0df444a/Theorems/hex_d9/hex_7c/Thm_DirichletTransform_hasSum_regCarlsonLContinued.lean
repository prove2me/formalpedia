-- Prove2me | Theorems.hex_d9.hex_7c.Thm_DirichletTransform_hasSum_regCarlsonLContinued
-- name    : DirichletTransform.hasSum_regCarlsonLContinued
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:43.850922+00:00
-- url     : https://prove2.me/theorems/d97cbe27-76d1-516c-99a4-17e1ca028690
-- title:
--   Dirichlet Transform: has Sum reg Carlson LContinued
-- statement:
--   The continued L-function has the R-polynomial Taylor representation on
--   the full unit polydisk, even at exceptional total parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Series.lean#L58-L64
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Series.lean#L58-L64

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

theorem DirichletTransform.hasSum_regCarlsonLContinued (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain)
    (hz1 : ‖fun i => z i - 1‖ < 1) :
    HasSum (fun n => carlsonLCoeff n t * regCarlsonR n (fun i => z i - 1) b)
      (regCarlsonLContinued t z hz b) := by sorry
