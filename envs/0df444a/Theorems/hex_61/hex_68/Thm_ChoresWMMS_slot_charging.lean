-- Prove2me | Theorems.hex_61.hex_68.Thm_ChoresWMMS_slot_charging
-- name    : ChoresWMMS.slot_charging
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:57:06.51047+00:00
-- url     : https://prove2.me/theorems/61687cfb-3ebf-52c0-a2e7-487389221a59
-- title:
--   Slot charging: a chore reaching slot $s+1$ costs at most slot $s$'s fractional cost
-- statement:
--   Charging step of the additive assignment rounding: a chore that reaches slot $s+1$ costs at most the fractional cost of slot $s$ per unit of mass.
--
--   Let chores $0,1,\dots,n-1$ have fractional masses $x_k\ge0$ and costs $c_0\ge c_1\ge\cdots$ (nonincreasing). Lay the masses consecutively on the line: chore $k$ occupies $[X_k,X_{k+1})$ with $X_k=\sum_{j<k}x_j$. Unit slot $s$ is $[s,s+1)$, and the mass that slot $s$ receives from a prefix of total mass $z$ is $F_s(z)=\min\{\max\{z-s,0\},1\}$, so chore $k$ puts $F_s(X_{k+1})-F_s(X_k)$ into slot $s$. If chore $h$ has a positive portion in slot $s+1$, then
--   $$
--   c_h\cdot\big(F_s(X_n)-F_s(X_0)\big)\;\le\;\sum_{k<n}c_k\big(F_s(X_{k+1})-F_s(X_k)\big).
--   $$
--   The left factor is the total mass of slot $s$ and the right side is its fractional cost. In particular, if slot $s$ is full, its fractional cost is at least $c_h$.
--
--   This is the key inequality in the proof of Lemma 4.9: "Because the fractional pieces were ordered by decreasing cost, every positive fractional piece in the preceding slot $(i,k-1)$ has cost at least $c_{ih}$. That preceding slot is full, of total mass one. Its fractional cost is therefore at least $c_{ih}$." Summing these charges over the matched slots bounds the integral load by $L_i+b_i$.
--
--   **Formalization Note** Chores and slots are indexed by natural numbers from $0$; $X$ and $F$ are given by their defining equations as hypotheses.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), proof of Lemma 4.9 (Additive assignment rounding), p. 10: 'Suppose a chore h is matched to slot (i, k) with k ≥ 2. Because the fractional pieces were ordered by decreasing cost, every positive fractional piece in the preceding slot (i, k − 1) has cost at least c_ih. That preceding slot is full, of total mass one. Its fractional cost is therefore at least c_ih.'

import Mathlib

namespace ChoresWMMS

open Finset

theorem slot_charging (n : ℕ) (x c : ℕ → ℝ) (hx : ∀ k, 0 ≤ x k) (hc : ∀ j k, j ≤ k → c k ≤ c j)
    (X : ℕ → ℝ) (hXdef : ∀ k, X k = ∑ j ∈ range k, x j)
    (F : ℕ → ℝ → ℝ) (hFdef : ∀ s z, F s z = min (max (z - s) 0) 1) (s h : ℕ)
    (hpos : 0 < F (s + 1) (X (h + 1)) - F (s + 1) (X h)) :
    c h * (F s (X n) - F s (X 0)) ≤ ∑ k ∈ range n, c k * (F s (X (k + 1)) - F s (X k)) := by sorry

end ChoresWMMS
