-- Prove2me | Theorems.hex_64.hex_ec.Thm_A227244_conjecture3
-- name    : A227244.conjecture3
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T13:09:54.378701+00:00
-- url     : https://prove2.me/theorems/64ecd701-3a33-5772-ac8a-b18932cbc318
-- title:
--   Wu's Conjecture 3 for OEIS A227244: $a(72n+32) = 149$ outside Conjectures 1 and 2
-- statement:
--   For $k \ge 0$ let $G_k = (2^{2^k}+1)\,2^{2^{2^k}}-1$ and let $a(k)$ be its least prime factor (OEIS A227244). If $n \ge 0$ and $72n+32$ lies in neither progression $20j+16$ nor $220j+8$ (the indices covered by Conjectures 1 and 2), then $a(72n+32) = 149$. Wu's wording is that $a(72n+32) = 149$ when $a(72n+32)$ is not covered by Conjectures 1 and 2; this formalizes it as the index lying outside both progressions. See `A227244.third_complete` for the value on every $n$.
--
--   **Formalization Note** The least prime factor is `Nat.minFac`, which for a number at least 2 is its smallest prime divisor.
--
--   Source: OEIS [A227244](https://oeis.org/A227244), $a(k)$ = smallest prime factor of $G_k = (2^{2^k}+1)\,2^{2^{2^k}}-1$; Conjectures 1 to 4 there (Chai Wah Wu, 10 July 2026) state $a(20n+16) = 101$, $a(220n+8) = 47$, $a(72n+32) = 149$ when $72n+32$ is not covered by Conjectures 1 and 2, and $a(168n+43) = 59$ when $n \not\equiv 26 \pmod{55}$. Proof by Rasmus Østergaard, with assistance from ChatGPT: a finite certificate over every odd divisor $3 \le d \le 149$, evaluated by the Lean kernel (`decide +kernel`, no `native_decide`). This is not the first proof: H. Ma and W. Zhang's preprint (Zenodo, doi:10.5281/zenodo.24410622, November 2026) gives the same exact values, including the excluded classes.
-- source:
--   Chai Wah Wu, Conjectures 1-4 in OEIS A227244 (Jul 10 2026), https://oeis.org/A227244

import Mathlib.Data.Nat.Prime.Basic

theorem A227244.conjecture3 (n : ℕ)
    (h1 : ∀ j : ℕ, 72 * n + 32 ≠ 20 * j + 16)
    (h2 : ∀ j : ℕ, 72 * n + 32 ≠ 220 * j + 8) :
    ((2 ^ (2 ^ (72 * n + 32)) + 1) * 2 ^ (2 ^ (2 ^ (72 * n + 32))) - 1 : ℕ).minFac = 149 := by sorry
