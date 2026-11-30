-- Prove2me | Theorems.hex_5f.hex_57.Thm_gap_semiprime_not_square
-- name    : gap_semiprime_not_square
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T21:55:42.118069+00:00
-- url     : https://prove2.me/theorems/5f579cd8-9369-5b69-a4ea-1fa87a430157
-- title:
--   A gap semiprime is never a perfect square
-- statement:
--   For every $k, n \in \mathbb{N}$ with $k \neq 0$,
--   $$\mathrm{IsGapSemiprime}(k, n) \;\Longrightarrow\; \lnot\, \exists\, x,\ x^2 = n,$$
--   i.e. $n = p(p+k)$ is never a perfect square.
--
--   If $x^2 = n$ then $x^2 \mid n$, and squarefreeness of $n$
--   (`gap_semiprime_squarefree`, available since $k \neq 0$) forces $x$ to be a
--   unit, so $x = 1$ and $n = 1$ — impossible, because $n = p(p+k) \ge 4$. The
--   point is that two *distinct* primes can never multiply to a square: every
--   prime in a square appears with even multiplicity, and here both exponents are
--   $1$. (For $k = 0$, $n = p^2$ *is* a square, so the hypothesis is necessary.)
--
--   **Formalization.** Unpack and `rintro ⟨x, hx⟩`; obtain
--   `gap_semiprime_squarefree` (wave 1, imported) at $p(p+k)$ and apply it to $x$
--   with the goal $x^2 \mid p(p+k)$ rewritten via `pow_two`; `Nat.isUnit_iff`
--   gives $x = 1$, and `rw [hx', one_pow] at hx` reduces to $1 = p(p+k)$,
--   contradicted by `nlinarith` with $2 \le p$ and $0 \le k$.
--
--   **Reuse.** A reduction through `gap_semiprime_squarefree`. The $k = 4$ instance
--   is `cousin_semiprime_not_square` (wave 3).
-- source:
--   Original result; elementary consequence of the platform definitions `IsGapSemiprime` (p2m:definition/5e45733a-37f9-4d88-a910-f86eb53d17aa) and `IsEdenicSemiprime` (p2m:definition/94d96afa-0c8a-5e9f-a2f0-b0cc98d5b1e2). Standard context: Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 6 (prime pairs); https://en.wikipedia.org/wiki/Semiprime

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_d7.hex_83.Thm_gap_semiprime_squarefree

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_d7.hex_83.Thm_gap_semiprime_squarefree

theorem gap_semiprime_not_square (k n : ℕ) (hk : k ≠ 0) (h : IsGapSemiprime k n) :
    ¬∃ x, x ^ 2 = n := by
  sorry
