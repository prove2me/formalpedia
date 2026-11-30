-- Prove2me | Theorems.hex_67.hex_fd.Thm_CountingLinExt33_binomial_chain
-- name    : CountingLinExt33.binomial_chain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:26:05.303546+00:00
-- url     : https://prove2.me/theorems/67fda17c-74a7-5563-b3cd-2c26f482457c
-- title:
--   §5 — $\binom{b+2s+1}{2s+1}\le\binom{b+r+1}{r+1}=\frac{b+r+1}{r+1}\binom{b+r}{r}\le(n+1)\binom{b+r}{r}$
-- statement:
--   Let $b,r,s,n\ge 0$ be integers with $2s\le r$ and $b+r\le n$. Then
--   $$\binom{b+2s+1}{2s+1}\le\binom{b+r+1}{r+1}=\frac{b+r+1}{r+1}\binom{b+r}{r}\le(n+1)\binom{b+r}{r}.$$
--
--   **Formalization Note** The middle equality is stated as $(r+1)\binom{b+r+1}{r+1}=(b+r+1)\binom{b+r}{r}$.
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725 (manuscript dated October 26, 2026; sha256 39412ca8…f151825), §5, p. 9 (proof of Theorem 1, the second display)

import Mathlib

namespace CountingLinExt33

theorem binomial_chain (n b r s : ℕ) (hn : b + r ≤ n) (hs : 2 * s ≤ r) :
    Nat.choose (b + 2 * s + 1) (2 * s + 1) ≤ Nat.choose (b + r + 1) (r + 1) ∧
    (r + 1) * Nat.choose (b + r + 1) (r + 1) = (b + r + 1) * Nat.choose (b + r) r ∧
    Nat.choose (b + r + 1) (r + 1) ≤ (n + 1) * Nat.choose (b + r) r := by sorry

end CountingLinExt33
