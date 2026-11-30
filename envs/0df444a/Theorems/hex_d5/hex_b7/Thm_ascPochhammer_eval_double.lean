-- Prove2me | Theorems.hex_d5.hex_b7.Thm_ascPochhammer_eval_double
-- name    : ascPochhammer_eval_double
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:28.804054+00:00
-- url     : https://prove2.me/theorems/d5b7e6c0-8891-5c40-b4a0-6ff34fb866f0
-- title:
--   asc Pochhammer eval double: asc Pochhammer eval double
-- statement:
--   Duplication of ascending Pochhammer symbols, in division-free multiplicative form.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Identities.lean#L36-L46
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Identities.lean#L36-L46

module
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
set_option autoImplicit true
@[expose] public section
open Polynomial
public section
noncomputable section

theorem ascPochhammer_eval_double {R : Type*} [Field R] [CharZero R] (p : R) (n : ℕ) :
    (ascPochhammer R (2 * n)).eval (2 * p) =
      4 ^ n * (ascPochhammer R n).eval p * (ascPochhammer R n).eval (p + 1 / 2) := by sorry
