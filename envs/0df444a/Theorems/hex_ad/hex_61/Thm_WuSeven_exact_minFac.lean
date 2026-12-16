-- Prove2me | Theorems.hex_ad.hex_61.Thm_WuSeven_exact_minFac
-- name    : WuSeven.exact_minFac
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T12:58:25.298016+00:00
-- url     : https://prove2.me/theorems/ad6119c1-a2c0-5cc7-8fa5-79cf3bc490d7
-- title:
--   Least prime factor of $2^{2^{300n+68}+2}+3$: 1399 if $n \equiv 19 \pmod{29}$, else 2251
-- statement:
--   For $k \ge 0$ let $a(k)$ be the least prime factor of $2^{2^k+2}+3$ (OEIS A248802). For every integer $n \ge 0$,
--
--   $$a(300n+68) = \begin{cases} 1399 & \text{if } n \equiv 19 \pmod{29},\\ 2251 & \text{otherwise.} \end{cases}$$
--
--   This settles Wu's Conjecture 7 and also gives the value on the residue class the conjecture excludes. The value $1399$ there is consistent with Wu's Conjecture 4 ($a(58m+26) = 1399$ outside the classes of Conjectures 1 to 3), since $300n+68 \equiv 26 \pmod{58}$ when $n \equiv 19 \pmod{29}$.
--
--   **Formalization Note** The least prime factor is `Nat.minFac`, which for a number at least 2 is its smallest prime divisor.
--
--   Source: OEIS [A248802](https://oeis.org/A248802), $a(k)$ = least prime factor of $2^{2^k+2}+3$; Conjecture 7 there (Chai Wah Wu, 13 July 2026) reads: if $n \not\equiv 19 \pmod{29}$, then $a(300n+68) = 2251$. Proof by Rasmus Østergaard, with assistance from ChatGPT: a finite certificate over every divisor $2 \le d \le 2251$, evaluated by the Lean kernel (`decide +kernel`, no `native_decide`). This is not the first proof of Conjecture 7: D. Bhattacharjee's preprint (preprints.org 202612.0981, December 2026) proves it on paper, and the GitHub repository anaxia-research/a248802-least-prime-factors gives a Lean proof.
-- source:
--   Chai Wah Wu, Conjecture 7 in OEIS A248802 (Jul 13 2026), https://oeis.org/A248802

import Mathlib.Data.Nat.Prime.Basic

theorem WuSeven.exact_minFac (n : ℕ) :
    (2 ^ (2 ^ (300 * n + 68) + 2) + 3 : ℕ).minFac = if n % 29 = 19 then 1399 else 2251 := by sorry
