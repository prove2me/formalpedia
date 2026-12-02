-- Prove2me | Theorems.hex_8c.hex_73.Thm_APFPaper5_K1_bill_of_repeated_draw
-- name    : APFPaper5.K1.bill_of_repeated_draw
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-14T06:10:45.283204+00:00
-- url     : https://prove2.me/theorems/8c737681-b163-4fa4-a336-aee549e371d1
-- title:
--   Bill of repeated draw
-- statement:
--   At a fixed starting context, consider a sequence of complete words and their actual kept records. Suppose each next set is the union of the previous set and a disjoint increment, and every increment has the same total charge b. With the B06 price per record, the calibrated bill of word n equals the initial bill plus n times b. The underlying finite-sum theorem also permits arbitrary real record weights.
-- source:
--   Sib v44 Theorems/Thm_APFPaper5_K1_bill_is_a_sum.lean:52

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper5.K1
end APFPaper5.K1
open APFPaper5.K1

theorem APFPaper5.K1.bill_of_repeated_draw {Rec : Type*} [DecidableEq Rec] (w : Rec → ℝ) (b : ℝ)
    (K N : ℕ → Finset Rec) (hstep : ∀ n : ℕ, K (n + 1) = K n ∪ N n)
    (hnew : ∀ n : ℕ, Disjoint (K n) (N n)) (hb : ∀ n : ℕ, ∑ r ∈ N n, w r = b) (n : ℕ) :
    ∑ r ∈ K n, w r = ∑ r ∈ K 0, w r + n * b := by sorry
