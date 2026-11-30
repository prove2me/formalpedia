-- Prove2me | Theorems.hex_4f.hex_96.Thm_RecoveryStorage3SUM_Tradeoff_others_avg
-- name    : RecoveryStorage3SUM.Tradeoff.others_avg
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:19:43.190931+00:00
-- url     : https://prove2.me/theorems/4f96434b-192a-5636-9c0b-2f98c797818e
-- title:
--   Lemma 4.6: $\sum_{q}\sum_{s\equiv_q c,\,s\ne c}w(s)\le(\sum_s w(s))\log D/\log P$
-- statement:
--   Average collision weight over primes, expectation step of Lemma 4.6 in counting form, Section 4.2, p.12.
--
--   Let $U\subseteq\mathbb Z$ be finite (the unmarked values), let $w:U\to[0,\infty)$ (with $w(s)=\mathrm{count}(s)$), and let $c$ be the target. Suppose $|s-c|\le D$ for all $s\in U$, where $D\ge1$, and let $\mathcal P$ be a finite set of primes, all at least $P\ge2$. Then
--
--   $$\sum_{q\in\mathcal P}\ \sum_{\substack{s\in U,\ s\ne c\\ s\equiv c\ (\mathrm{mod}\ q)}}w(s)\le\Bigl(\sum_{s\in U}w(s)\Bigr)\cdot\frac{\log D}{\log P}.$$
--
--   The inner sum is the number of pairs of $M_r$ (for the prime $q$) whose sum differs from $c$ (lemma others_by_sum). Dividing by $|\mathcal P|$ gives its expectation over a uniformly random prime. With $\sum_s\mathrm{count}(s)\le n^2$, $D=n^{O(1)}$, and $\mathcal P$ the $\Theta(R/\log R)$ primes of $[R,2R)$ for $R=n^{2-\delta}\log^3 n$, this is the bound $O(n^\delta/\log^2 n)$ in the proof of Lemma 4.6.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.2, proof of Lemma 4.6 ('an unmarked value s != c contributes count(s) pairs and only when s = c mod p, which by Lemma 2.2 happens with probability ... As sum_s count(s) <= n^2, the expected contribution is O(n^delta / log^2 n)'), p.12

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Lemma 4.6, expectation step in counting form, p.12: summed over a set `Pr` of primes
(all `≥ P ≥ 2`), the weight `∑_{s ≠ c, s ≡ c (mod q)} w(s)` of the unmarked values `s ∈ U` colliding
with `c` (with `w(s) = count(s) ≥ 0` and `|s - c| ≤ D`, `D ≥ 1`) is at most
`(∑_s w(s)) · log D / log P`; dividing by `|Pr|` bounds the expectation over a uniform prime. -/
theorem others_avg (U : Finset ℤ) (w : ℤ → ℝ) (hw : ∀ s ∈ U, 0 ≤ w s) (c : ℤ) (D : ℝ)
    (hD1 : 1 ≤ D) (hD : ∀ s ∈ U, ((s - c).natAbs : ℝ) ≤ D) (Pr : Finset ℕ) (P : ℕ) (hP : 2 ≤ P)
    (hPr : ∀ q ∈ Pr, q.Prime ∧ P ≤ q) :
    ∑ q ∈ Pr, ∑ s ∈ U.filter (fun s => s ≠ c ∧ (q : ℤ) ∣ s - c), w s ≤
      (∑ s ∈ U, w s) * (Real.log D / Real.log P) := by sorry

end RecoveryStorage3SUM.Tradeoff
