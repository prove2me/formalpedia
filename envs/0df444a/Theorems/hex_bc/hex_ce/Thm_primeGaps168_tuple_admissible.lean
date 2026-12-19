-- Prove2me | Theorems.hex_bc.hex_ce.Thm_primeGaps168_tuple_admissible
-- name    : primeGaps168_tuple_admissible
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T13:50:42.473566+00:00
-- url     : https://prove2.me/theorems/bcceb91f-c687-5ad8-acf6-4e823baaaf88
-- title:
--   Admissibility of Li’s $37$ shifts of diameter $168$
-- statement:
--   Let $H=\{0,6,10,12,16,22,28,30,36,40,48,52,58,66,70,72,78,82,90,96,100,106,112,118,120,126,132,136,138,142,148,150,156,160,162,166,168\}$. For every prime $p$, there is an integer $0\le r<p$ for which no element of $H$ is congruent to $r$ modulo $p$.
-- source:
--   Xinrui Li, Prime gaps of at most 168 from a 37-dimensional sieve, https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/paper/main.pdf, Section 2.1, pp. 4–5 and equation (1), p. 3

import Mathlib
open Finset

theorem primeGaps168_tuple_admissible (p : ℕ) (hp : p.Prime) :
    ∃ r : ℕ, r < p ∧ ∀ h ∈ ({0,6,10,12,16,22,28,30,36,40,48,52,58,66,70,72,78,82,90,96,
        100,106,112,118,120,126,132,136,138,142,148,150,156,160,162,166,168} : Finset ℕ), h % p ≠ r := by sorry
