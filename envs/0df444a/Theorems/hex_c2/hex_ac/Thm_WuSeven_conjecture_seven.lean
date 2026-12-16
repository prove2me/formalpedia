-- Prove2me | Theorems.hex_c2.hex_ac.Thm_WuSeven_conjecture_seven
-- name    : WuSeven.conjecture_seven
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T12:58:25.880947+00:00
-- url     : https://prove2.me/theorems/c2acbd6d-7b87-56c0-95ab-e18a220d0e3a
-- title:
--   Wu's Conjecture 7 for OEIS A248802
-- statement:
--   Wu's Conjecture 7 for OEIS A248802. For $k \ge 0$ let $a(k)$ be the least prime factor of $2^{2^k+2}+3$. If $n \ge 0$ and $n \not\equiv 19 \pmod{29}$, then
--
--   $$a(300n+68) = 2251.$$
--
--   The excluded class is exactly where $1399$ divides $2^{2^{300n+68}+2}+3$; see `WuSeven.exact_minFac`.
--
--   **Formalization Note** The least prime factor is `Nat.minFac`.
--
--   Source: OEIS [A248802](https://oeis.org/A248802), $a(k)$ = least prime factor of $2^{2^k+2}+3$; Conjecture 7 there (Chai Wah Wu, 13 July 2026) reads: if $n \not\equiv 19 \pmod{29}$, then $a(300n+68) = 2251$. Proof by Rasmus Østergaard, with assistance from ChatGPT: a finite certificate over every divisor $2 \le d \le 2251$, evaluated by the Lean kernel (`decide +kernel`, no `native_decide`). This is not the first proof of Conjecture 7: D. Bhattacharjee's preprint (preprints.org 202612.0981, December 2026) proves it on paper, and the GitHub repository anaxia-research/a248802-least-prime-factors gives a Lean proof.
-- source:
--   Chai Wah Wu, Conjecture 7 in OEIS A248802 (Jul 13 2026), https://oeis.org/A248802

import Mathlib.Data.Nat.Prime.Basic

theorem WuSeven.conjecture_seven (n : ℕ) (hn : n % 29 ≠ 19) :
    (2 ^ (2 ^ (300 * n + 68) + 2) + 3 : ℕ).minFac = 2251 := by sorry
