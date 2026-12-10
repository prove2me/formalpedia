-- Prove2me | Theorems.hex_d7.hex_a5.Thm_BlumeMayle2026_prop9
-- name    : BlumeMayle2026.prop9
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:29:41.481281+00:00
-- url     : https://prove2.me/theorems/d7a5f3bd-8d3c-5b68-bfbc-902eff034761
-- title:
--   Proposition 9: jumps between squarefree semiprimes
-- statement:
--   If $h>0$ and $n$, $n+h$ are squarefree semiprimes, then (1) holds iff there are $p,a,b$ with $a>b>0$, $p,p+a-b,p+a+b,p+2a$ all prime, $n=p(p+2a)$ and $n+h=(p+a-b)(p+a+b)$. In this case $h=a^2-b^2$.
-- source:
--   O. Blume and J. Mayle, Simultaneous jumps of the totient and sum-of-divisors functions at squarefree integers, arXiv:2612.11267v1 (2026), Proposition 9

import Definitions.hex_72.hex_93.Def_BlumeMayle2026_Defs
import Mathlib

namespace BlumeMayle2026

theorem prop9 {n h : ℕ} (hh : 0 < h) (hn : IsSqfreeSemiprime n) (hnh : IsSqfreeSemiprime (n + h)) :
    (Jump n h ↔ ∃ p a b : ℕ, b < a ∧ 0 < b ∧ p.Prime ∧ (p + a - b).Prime ∧ (p + a + b).Prime ∧
      (p + 2 * a).Prime ∧ n = p * (p + 2 * a) ∧ n + h = (p + a - b) * (p + a + b)) ∧
    (∀ p a b : ℕ, b < a → n = p * (p + 2 * a) → n + h = (p + a - b) * (p + a + b) →
      h = a ^ 2 - b ^ 2) := by sorry

end BlumeMayle2026
