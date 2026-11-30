-- Prove2me | Theorems.hex_50.hex_09.Thm_DirichletTransform_regCarlsonSSeries_option_zero
-- name    : DirichletTransform.regCarlsonSSeries_option_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:17:57.352423+00:00
-- url     : https://prove2.me/theorems/50099cdf-dd19-595c-b4d1-5cc057febd79
-- title:
--   Dirichlet Transform: reg Carlson SSeries option zero
-- statement:
--   Deleting a zero parameter from the entire regularized `S` function.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/ZeroParameter.lean#L90-L93
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/ZeroParameter.lean#L90-L93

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

theorem DirichletTransform.regCarlsonSSeries_option_zero [Nonempty ι]
    {b : Option ι → ℂ} (hb : b none = 0) (z : Option ι → ℂ) :
    regCarlsonSSeries z b = regCarlsonSSeries (z ∘ some) (b ∘ some) := by sorry
