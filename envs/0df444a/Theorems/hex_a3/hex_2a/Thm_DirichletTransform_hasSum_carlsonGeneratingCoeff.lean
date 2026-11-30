-- Prove2me | Theorems.hex_a3.hex_2a.Thm_DirichletTransform_hasSum_carlsonGeneratingCoeff
-- name    : DirichletTransform.hasSum_carlsonGeneratingCoeff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:33:43.624552+00:00
-- url     : https://prove2.me/theorems/a32a0625-dbdc-5a1c-9955-473b390c31d7
-- title:
--   Dirichlet Transform: has Sum carlson Generating Coeff
-- statement:
--   The generating series attached to a subset of the Carlson coordinates.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Generating.lean#L179-L242
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Generating.lean#L179-L242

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

theorem DirichletTransform.hasSum_carlsonGeneratingCoeff (s : Finset ι) (b z : ι → ℂ) (t : ℂ)
    (ht : ∀ i ∈ s, ‖t * z i‖ < 1) :
    HasSum (fun n : ℕ =>
      carlsonGeneratingCoeff s b z n / (n.factorial : ℂ) * t ^ n)
      (∏ i ∈ s, 1 / (1 - t * z i) ^ (b i)) ∧
    Summable (fun n : ℕ =>
      ‖carlsonGeneratingCoeff s b z n / (n.factorial : ℂ) * t ^ n‖) := by sorry
