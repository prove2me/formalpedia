-- Prove2me | Theorems.hex_92.hex_a7.Thm_ascPochhammer_eval_add
-- name    : ascPochhammer_eval_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:28:23.250557+00:00
-- url     : https://prove2.me/theorems/92a7fd0a-fe1f-4325-9f78-b43dfde7cc61
-- title:
--   asc Pochhammer eval add: asc Pochhammer eval add
-- statement:
--   **Chu–Vandermonde identity** for the rising factorial.
--
--   This is the ascending counterpart of `Ring.descPochhammer_smeval_add`.  In Appell's notation
--   it is \((r+s,k)=\sum_m \binom{k}{m}(r,m)(s,k-m)\).
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Vandermonde.lean#L40-L56
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Vandermonde.lean#L40-L56

module
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.Binomial
public import Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde
set_option autoImplicit true
@[expose] public section
open Finset Polynomial
public section
noncomputable section
variable {R : Type*}

theorem ascPochhammer_eval_add [CommSemiring R] (r s : R) (k : ℕ) :
    (ascPochhammer R k).eval (r + s) =
      ∑ ij ∈ antidiagonal k,
        (k.choose ij.1 : R) *
          ((ascPochhammer R ij.1).eval r * (ascPochhammer R ij.2).eval s) := by sorry
