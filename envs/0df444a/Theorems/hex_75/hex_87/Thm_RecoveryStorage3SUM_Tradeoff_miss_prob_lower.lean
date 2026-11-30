-- Prove2me | Theorems.hex_75.hex_87.Thm_RecoveryStorage3SUM_Tradeoff_miss_prob_lower
-- name    : RecoveryStorage3SUM.Tradeoff.miss_prob_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:57:49.407703+00:00
-- url     : https://prove2.me/theorems/75876374-3d35-4e82-9f1c-f6c4787f9ffd
-- title:
--   Lemma 4.1 sharpness: $\binom bm/\binom am\ge((b-m+1)/(a-m+1))^m$
-- statement:
--   A lower bound for the miss probability in Lemma 4.1 (p.10).
--
--   Let $m\le b\le a$ be natural numbers. A uniformly random $m$-element subset of an $a$-element universe avoids a fixed set of $a-b$ elements with probability $\binom bm/\binom am$, and
--
--   $$\Bigl(\frac{b-m+1}{a-m+1}\Bigr)^{m}\ \le\ \frac{\binom bm}{\binom am}.$$
--
--   In Lemma 4.1 the sampled set $R$ misses all witnesses of a target $c$ with probability at most $(1-\mathrm{count}(c)/n)^{|R|}$ (with $a=n$, $b=n-\mathrm{count}(c)$, $m=|R|$). The present lower bound shows that this estimate is essentially tight: as long as $|R|\ll n-\mathrm{count}(c)$, the miss probability is not much smaller than $(1-\mathrm{count}(c)/n)^{|R|}$. Consequently, the sample size $|R|=\Theta((n/\mathrm{count})\log n)$ used in the analysis cannot be reduced by more than a constant factor.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, Lemma 4.1 (miss probability (1 - count(c)/n)^{|R|}), p.10; matching lower bound

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Lower bound for the miss probability of Lemma 4.1 (p.10): a uniformly random `m`-subset of an
`a`-element universe avoids a fixed set of `a - b` "witness" elements with probability
`C(b, m) / C(a, m) ≥ ((b - m + 1) / (a - m + 1))^m`. Together with the upper bound
`C(b, m) / C(a, m) ≤ (b / a)^m` this pins the miss probability between two `m`-th powers. -/
theorem miss_prob_lower (a b m : ℕ) (hb : b ≤ a) (hm : m ≤ b) :
    (((b : ℝ) - m + 1) / ((a : ℝ) - m + 1)) ^ m ≤ (b.choose m : ℝ) / (a.choose m : ℝ) := by sorry

end RecoveryStorage3SUM.Tradeoff
