-- Prove2me | Theorems.hex_d8.hex_3e.Thm_DirichletTransform_regCarlsonSSeries_update_of_param_zero
-- name    : DirichletTransform.regCarlsonSSeries_update_of_param_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:17:37.910999+00:00
-- url     : https://prove2.me/theorems/d83e8ce1-a5ba-5165-980e-e32405badd29
-- title:
--   Dirichlet Transform: reg Carlson SSeries update of param zero
-- statement:
--   The entire regularized `S` function does not depend on a zero-parameter node.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/ZeroParameter.lean#L56-L60
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/ZeroParameter.lean#L56-L60

module
public import Definitions.hex_d4.hex_f8.Def_Carlson_Aggregation
public import Definitions.hex_f2.hex_d4.Def_Carlson_RPolynomial_Generating
public import Definitions.hex_a0.hex_2e.Def_Carlson_RPolynomial_TaylorContinuation
public import Definitions.hex_78.hex_5c.Def_Carlson_ZeroParameter
set_option autoImplicit true
@[expose] public section
open Complex Finset Polynomial
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonSSeries_update_of_param_zero {b : ι → ℂ}
    (z : ι → ℂ) (i : ι) (hbi : b i = 0) (w : ℂ) :
    regCarlsonSSeries (Function.update z i w) b = regCarlsonSSeries z b := by sorry
