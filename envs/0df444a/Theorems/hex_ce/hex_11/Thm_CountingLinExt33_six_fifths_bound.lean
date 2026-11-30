-- Prove2me | Theorems.hex_ce.hex_11.Thm_CountingLinExt33_six_fifths_bound
-- name    : CountingLinExt33.six_fifths_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:26:17.474029+00:00
-- url     : https://prove2.me/theorems/ce110218-aad0-5f31-8da3-6c245092cd22
-- title:
--   §5 — $2^{r}\binom{b+r}{r}\le 10^{r}(6/5)^{b+r}\le 33^{(b+r)/6}$ when $b\ge 5r$
-- statement:
--   For all integers $b,r\ge 0$, by the binomial theorem,
--   $$\Bigl(\frac65\Bigr)^{b+r}\ \ge\ \binom{b+r}{r}5^{-r}.$$
--   If moreover $b\ge 5r$, so that $r\le(b+r)/6$, then
--   $$2^{r}\binom{b+r}{r}\le 10^{r}\Bigl(\frac65\Bigr)^{b+r}\le\Bigl[10\Bigl(\frac65\Bigr)^{6}\Bigr]^{(b+r)/6}\le 33^{(b+r)/6}.$$
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725 (manuscript dated October 26, 2026; sha256 39412ca8…f151825), §5, pp. 9–10 (proof of Theorem 1, the third and fourth displays)

import Mathlib

namespace CountingLinExt33

theorem six_fifths_bound (b r : ℕ) :
    ((Nat.choose (b + r) r : ℝ) / 5 ^ r ≤ (6 / 5 : ℝ) ^ (b + r)) ∧
    (5 * r ≤ b →
      (2 : ℝ) ^ r * (Nat.choose (b + r) r : ℝ) ≤ 10 ^ r * (6 / 5 : ℝ) ^ (b + r) ∧
      (10 : ℝ) ^ r * (6 / 5 : ℝ) ^ (b + r) ≤ (10 * (6 / 5 : ℝ) ^ 6) ^ (((b + r : ℕ) : ℝ) / 6) ∧
      (10 * (6 / 5 : ℝ) ^ 6) ^ (((b + r : ℕ) : ℝ) / 6) ≤ (33 : ℝ) ^ (((b + r : ℕ) : ℝ) / 6)) := by sorry

end CountingLinExt33
