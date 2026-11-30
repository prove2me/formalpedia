-- Prove2me | Theorems.hex_c1.hex_c5.Thm_RecoveryStorage3SUM_Tradeoff_case3_primes
-- name    : RecoveryStorage3SUM.Tradeoff.case3_primes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:28:37.729202+00:00
-- url     : https://prove2.me/theorems/c1c559ff-6b7f-5b4c-8ae4-4e5ae6707219
-- title:
--   Lemma 4.3, case 3: $\sum_q|\{(b,b'):b\ne b',\,b\equiv_q b'\}|\le|B|^2\log D/\log P$
-- statement:
--   Expected case-3 contribution in counting form, proof of Lemma 4.3 (case 3), Section 4.1, p.11.
--
--   Let $B\subseteq\mathbb Z$ be finite with $|b-b'|\le D$ for all $b,b'\in B$, where $D\ge1$, and let $\mathcal P$ be a finite set of primes, all at least $P\ge2$. Then
--
--   $$\sum_{q\in\mathcal P}\bigl|\{(b,b')\in B\times B:\ b\ne b',\ b\equiv b'\ (\mathrm{mod}\ q)\}\bigr|\le|B|^2\cdot\frac{\log D}{\log P}.$$
--
--   In case 3 of Lemma 4.3 ($a=a'$ and $a+b\ne a'+b'$), an ordered pair is a triple $(a,b,b')$ with $b\ne b'$ and $b\equiv_p b'$ (lemma case3_reduce). Multiplying the bound by $|A|\le n$ and dividing by $|\mathcal P|=\Theta(R/\log R)$ gives an expected case-3 contribution of $O(n^3\log n/R)=O(n^{1+\delta}/\log^2 n)$ over a uniformly random prime of $[R,2R)$, $R=n^{2-\delta}\log^3 n$, as stated in the paper.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.3, case 3 ('b = b' mod p which occurs with probability O(1/(n^{2-delta} log^2 n)) by (b) ... at most n^3 triples'), p.11

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Lemma 4.3, case 3, counting form, p.11: summed over a set `Pr` of primes (all
`≥ P ≥ 2`), the number of ordered pairs `(b, b') ∈ B × B` with `b ≠ b'` and `b ≡ b' (mod q)` is at
most `|B|² · log D / log P`, where `|b - b'| ≤ D` (`D ≥ 1`); with the factor `|A|` for the common
first coordinate, this bounds the expected case-3 contribution over a uniform prime. -/
theorem case3_primes (B : Finset ℤ) (D : ℝ) (hD1 : 1 ≤ D)
    (hD : ∀ b ∈ B, ∀ b' ∈ B, ((b - b').natAbs : ℝ) ≤ D) (Pr : Finset ℕ) (P : ℕ) (hP : 2 ≤ P)
    (hPr : ∀ q ∈ Pr, q.Prime ∧ P ≤ q) :
    (∑ q ∈ Pr, (((B ×ˢ B).filter (fun x => x.1 ≠ x.2 ∧ (q : ℤ) ∣ x.1 - x.2)).card : ℝ)) ≤
      (B.card : ℝ) ^ 2 * (Real.log D / Real.log P) := by sorry

end RecoveryStorage3SUM.Tradeoff
