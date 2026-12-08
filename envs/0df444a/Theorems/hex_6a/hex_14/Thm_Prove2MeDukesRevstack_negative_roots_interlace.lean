-- Prove2me | Theorems.hex_6a.hex_14.Thm_Prove2MeDukesRevstack_negative_roots_interlace
-- name    : Prove2MeDukesRevstack.negative_roots_interlace
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:25:54.852192+00:00
-- url     : https://prove2.me/theorems/6a145e9f-b848-55c1-a698-460214ff7fac
-- title:
--   Distinct negative roots and strict interlacing at every nondegenerate size
-- statement:
--   For n=m+1≥3, the size-n polynomial is X times the product over m distinct negative roots, and the size-(n+1) polynomial is X times the product over m+1 distinct negative roots. In increasing order each size-n root lies strictly between its two neighbors in the larger set. [Original source](https://doi.org/10.37236/3583) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/dukes-revstack/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/dukes-revstack/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/dukes-revstack/FORMALIZATION.md)
-- source:
--   Mark Dukes, Conjecture 5.6, https://doi.org/10.37236/3583

import Definitions.hex_fb.hex_94.Def_Prove2MeDukesRevstack

open Prove2MeDukesRevstack

open scoped BigOperators

theorem Prove2MeDukesRevstack.negative_roots_interlace (m : ℕ) (hm : 2 ≤ m) :
    ∃ r : Fin m → ℝ, ∃ s : Fin (m+1) → ℝ,
      StrictMono r ∧ StrictMono s ∧ (∀ i, r i < 0) ∧ (∀ j, s j < 0) ∧
      revPoly (m+1)=Polynomial.X*(∏ i, (Polynomial.X-Polynomial.C (r i))) ∧
      revPoly (m+2)=Polynomial.X*(∏ j, (Polynomial.X-Polynomial.C (s j))) ∧
      ∀ i : Fin m, s i.castSucc < r i ∧ r i < s i.succ := by sorry
