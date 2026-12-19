-- Prove2me | Theorems.hex_bf.hex_cb.Thm_ChoresWMMS_slot_charging_sum
-- name    : ChoresWMMS.slot_charging_sum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:02:52.347978+00:00
-- url     : https://prove2.me/theorems/bfcb52d0-2cb0-5b26-96db-f3a134192097
-- title:
--   Slot charges sum to at most $L_i+b_i$ (Lemma 4.9)
-- statement:
--   Summing the slot charges gives the additive loss $L_i+b_i$ (proof of Lemma 4.9).
--
--   Let an agent have $q$ slots, numbered $1,\dots,q$ (indices $0,\dots,q-1$ in the formalization). Let $c_k\in\mathbb R$ be the cost of the chore matched to slot $k$ (take $c_k=0$ if no chore is matched), and let $F_k\ge0$ be the fractional cost placed in slot $k$. Let $b\ge0$ and $L$ be such that:
--
--   1. the first slot's chore costs at most $b$: $c_1\le b$;
--   2. the chore in every later slot is charged to the preceding slot: $c_{k+1}\le F_k$ for $1\le k<q$;
--   3. the fractional costs add up to at most the fractional load: $\sum_{k=1}^{q}F_k\le L$.
--
--   Then the integral load satisfies
--   $$
--   \sum_{k=1}^{q}c_k\ \le\ L+b .
--   $$
--
--   In Lemma 4.9 the chores are laid out by nonincreasing cost, so a chore in slot $k+1$ costs at most the fractional cost of the full slot $k$. The first slot's chore costs at most $b_i$, the largest supported cost. "Different matched slots $k\ge2$ charge to different preceding slots $k-1$", so summing the charges gives the bound $L_i+b_i$ of Lemma 4.9.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), proof of Lemma 4.9, p. 10: 'The cost of the item matched to her first slot, if any, is at most b_i. ... Different matched slots k ≥ 2 charge to different preceding slots k − 1, and none of these charges exceeds the corresponding preceding slot's fractional cost. Summing their charges is at most the total original fractional load of agent i, hence at most L_i. Adding the possible first-slot item gives integral load at most L_i + b_i.'

import Mathlib

namespace ChoresWMMS

open Finset

theorem slot_charging_sum (q : ℕ) (c F : ℕ → ℝ) (b L : ℝ) (hF : ∀ k, 0 ≤ F k)
    (hfirst : 0 < q → c 0 ≤ b) (hcharge : ∀ k, k + 1 < q → c (k + 1) ≤ F k)
    (hL : ∑ k ∈ range q, F k ≤ L) (hb : 0 ≤ b) :
    ∑ k ∈ range q, c k ≤ L + b := by sorry

end ChoresWMMS
