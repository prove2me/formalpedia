-- Prove2me | Theorems.hex_b6.hex_3e.Thm_PvsNP_rule224_exact_readout_from_double_zero_prefix
-- name    : PvsNP.rule224_exact_readout_from_double_zero_prefix
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T21:24:18.825469+00:00
-- url     : https://prove2.me/theorems/b63e00b1-4273-5d43-80c1-b7b2ce101392
-- title:
--   An exact first-double-zero readout for Rule 224
-- statement:
--   Consider the binary radius-one rule $F(a,b,c)=a\land(b\lor c)$ on the integer line, with initial row $x$. For a query at site $z$ and time $T$, read the initial window from $z-T$ through $z+T$. Count the ones before the first consecutive pair of zeros, or in the whole window if it has no such pair. The queried site is occupied exactly when the window starts with one and that count is at least $T+1$.
--
--   The test uses a count in a finite window and the first occurrence of a fixed two-letter pattern. Both operations support compressed descriptions of the initial row.
-- source:
--   Deterministic endpoint formulas for elementary cellular automata, Henryk Fukś, https://lie.ac.brocku.ca/~hfuks/solvableca.html, Rule 168 (the reflection of Rule 224). The moving-frame greedy count is the derivation used here.

import Mathlib

set_option autoImplicit false

theorem PvsNP.rule224_exact_readout_from_double_zero_prefix (seed : ℤ → Bool) (state : ℕ → ℤ → Prop) (scan : ℕ → ℤ → ℕ)
    (initial : ∀ i, state 0 i ↔ seed i = true)
    (step : ∀ t i, state (t+1) i ↔ state t (i-1) ∧ (state t i ∨ state t (i+1)))
    (empty : ∀ i, scan 0 i = 0)
    (single : ∀ i, scan 1 i = if seed i then 1 else 0)
    (extend : ∀ w i, scan (w+2) i =
      if seed i then 1 + scan (w+1) (i+1)
      else if seed (i+1) then 1 + scan w (i+2) else 0)
    (T : ℕ) (z : ℤ) :
    state T z ↔ seed (z - (T : ℤ)) = true ∧
      T+1 ≤ scan (2*T+1) (z - (T : ℤ)) := by sorry
