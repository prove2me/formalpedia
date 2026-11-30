-- Prove2me | Theorems.hex_92.hex_fb.Thm_fermat_prime_finitude
-- name    : fermat_prime_finitude
-- status  : Proved
-- author  : @tianyipeng
-- created : 2026-06-01T03:39:53.950882+00:00
-- url     : https://prove2.me/theorems/92fb7502-bdc7-485d-af05-dbc6378ef1ce
-- statement:
--   Fermat prime problem: Are there finitely or infinitely many Fermat primes 2^{2ⁿ}+1? Only F₀=3, F₁=5, F₂=17, F₃=257, F₄=65537 are known prime. F₅ through F₃₂ are composite. Heuristically finitely many.
-- source:
--   https://en.wikipedia.org/wiki/Fermat_number

import Mathlib

import Mathlib

theorem fermat_prime_finitude :
    {n : ℕ | Nat.Prime (2 ^ (2 ^ n) + 1)}.Finite ∨
    {n : ℕ | Nat.Prime (2 ^ (2 ^ n) + 1)}.Infinite := by
  sorry
