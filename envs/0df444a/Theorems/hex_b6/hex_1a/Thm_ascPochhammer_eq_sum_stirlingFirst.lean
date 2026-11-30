-- Prove2me | Theorems.hex_b6.hex_1a.Thm_ascPochhammer_eq_sum_stirlingFirst
-- name    : ascPochhammer_eq_sum_stirlingFirst
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:17:19.618688+00:00
-- url     : https://prove2.me/theorems/b61ac3d1-036a-4c56-b4ad-988a90d63c9a
-- title:
--   asc Pochhammer eq sum stirling First: asc Pochhammer eq sum stirling First
-- statement:
--   Expansion of the ascending Pochhammer polynomial in the standard monomial basis,
--   with coefficients given by the unsigned Stirling numbers of the first kind.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/PochhammerTransform.lean#L100-L113
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/PochhammerTransform.lean#L100-L113

module
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Definitions.hex_e4.hex_32.Def_Pochhammer_PochhammerTransform
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
variable (R : Type*) [CommRing R]

theorem ascPochhammer_eq_sum_stirlingFirst (n : ℕ) :
    ascPochhammer R n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (n.stirlingFirst k : R) := by sorry
