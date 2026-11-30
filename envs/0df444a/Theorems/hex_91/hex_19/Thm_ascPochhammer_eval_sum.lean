-- Prove2me | Theorems.hex_91.hex_19.Thm_ascPochhammer_eval_sum
-- name    : ascPochhammer_eval_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:29.401948+00:00
-- url     : https://prove2.me/theorems/91194c9a-1c38-56c7-b0f5-38321900565c
-- title:
--   asc Pochhammer eval sum: asc Pochhammer eval sum
-- statement:
--   **Multinomial Chu–Vandermonde identity** for the rising factorial.
--
--   In Appell's notation this is \((∑_i b_i,\,n)=\sum \mathrm{multinomial}(m)\,∏_i (b_i,m_i)\),
--   summed over multi-indices with \(|m|=n\).
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Vandermonde.lean#L79-L120
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Vandermonde.lean#L79-L120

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

theorem ascPochhammer_eval_sum [CommSemiring R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (b : ι → R) (n : ℕ) :
    (ascPochhammer R n).eval (∑ i ∈ s, b i) =
      ∑ m ∈ piAntidiag s n,
        (Nat.multinomial s m : R) *
          ∏ i ∈ s, (ascPochhammer R (m i)).eval (b i) := by sorry
