-- Prove2me | Theorems.hex_b1.hex_a1.Thm_Prove2MeKauersKoutschan_alternate_order_thirteen
-- name    : Prove2MeKauersKoutschan.alternate_order_thirteen
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T07:44:49.135246+00:00
-- url     : https://prove2.me/theorems/b1a193c6-6278-5c26-9a6d-3dc2ae1a2494
-- title:
--   The certified alternate recurrence
-- statement:
--   For every natural n, the factored order-thirteen recurrence applied to the same count has zero residual, including the first four initial indices. [Original source](https://arxiv.org/abs/2202.07966) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/kauers-koutschan-recurrence/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/kauers-koutschan-recurrence/FORMALIZATION.md)
-- source:
--   Kauers and Koutschan, Conjecture 10 in §6, and Spahn–Zeilberger Challenge 1, https://arxiv.org/abs/2202.07966

import Definitions.hex_8e.hex_6b.Def_Prove2MeKauersKoutschan

open Prove2MeKauersKoutschan

open scoped BigOperators

theorem Prove2MeKauersKoutschan.alternate_order_thirteen (n : ℕ) :
    let x := (n : ℚ)
    4*c (n+6)-4*(x+11)*c (n+5)-(8*x+75)*c (n+4)+(3-x)*c (n+3)
      -2*c (n+2)-(7*x+22)*c (n+1)-4*x*c n=0 := by sorry
