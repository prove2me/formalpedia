-- Prove2me | Theorems.hex_c9.hex_47.Thm_infinitely_many_amicable
-- name    : infinitely_many_amicable
-- status  : Open
-- author  : @tianyipeng
-- created : 2026-06-01T03:30:59.075888+00:00
-- url     : https://prove2.me/theorems/c9472cd7-fdbb-4494-a6d3-5beedb20ad3e
-- statement:
--   Infinitely many amicable pairs: Are there infinitely many pairs (m,n) where σ(m)=m+n and σ(n)=m+n? The 276 pairs known suggest yes. No proof of infinitude. Also open: do all amicable pairs have even sum?
-- source:
--   https://en.wikipedia.org/wiki/Amicable_numbers

import Mathlib

import Mathlib

theorem infinitely_many_amicable :
    {n : ℕ | ∃ m : ℕ, m ≠ n ∧
      (n.divisors.sum id - n) = m ∧
      (m.divisors.sum id - m) = n}.Infinite := by
  sorry
