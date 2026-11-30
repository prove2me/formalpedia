-- Prove2me | Theorems.hex_89.hex_df.Thm_DirichletTransform_summable_carlsonRPolynomialNumerator_div_factorial
-- name    : DirichletTransform.summable_carlsonRPolynomialNumerator_div_factorial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:33:59.140055+00:00
-- url     : https://prove2.me/theorems/89df9e05-fc1b-53d2-8682-df37f943e02c
-- title:
--   Dirichlet Transform: summable carlson RPolynomial Numerator div factorial
-- statement:
--   Within the common disk `‖t * z i‖ < 1`, the series of Carlson numerator
--   coefficients is summable.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Generating.lean#L261-L265
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Generating.lean#L261-L265

module
public import Definitions.hex_a6.hex_5e.Def_Carlson_RPolynomial_Estimates
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Data.Nat.Choose.Multinomial
public import Definitions.hex_02.hex_a3.Def_Pochhammer_BinomialSeries
public import Definitions.hex_f2.hex_d4.Def_Carlson_RPolynomial_Generating
set_option autoImplicit true
@[expose] public section
open Complex Filter Finset
open scoped Classical Topology Nat
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.summable_carlsonRPolynomialNumerator_div_factorial (b z : ι → ℂ) (t : ℂ)
    (ht : ∀ i, ‖t * z i‖ < 1) :
    Summable (fun n : ℕ =>
      carlsonRPolynomialNumerator n b z / (n.factorial : ℂ) * t ^ n) := by sorry
