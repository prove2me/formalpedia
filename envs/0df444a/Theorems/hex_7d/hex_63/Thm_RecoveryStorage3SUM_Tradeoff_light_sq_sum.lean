-- Prove2me | Theorems.hex_7d.hex_63.Thm_RecoveryStorage3SUM_Tradeoff_light_sq_sum
-- name    : RecoveryStorage3SUM.Tradeoff.light_sq_sum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:37:17.010046+00:00
-- url     : https://prove2.me/theorems/7d633d58-dda0-409f-b215-95bb347d279e
-- title:
--   Lemma 4.3, case 2: $\sum_{s} \mathrm{count}(s)^2 \le M|A||B|$ for light values
-- statement:
--   Proof of Lemma 4.3, case 2 (squared counts of light values), p.11.
--
--   Let $A,B\subseteq\mathbb Z$ be finite sets and, for $s\in\mathbb Z$, let
--
--   $$\mathrm{count}(s)=|\{a\in A: s-a\in B\}|$$
--
--   be the number of pairs of $A\times B$ summing to $s$. Let $U$ be a finite set of values that are all light, i.e. $\mathrm{count}(s)\le M$ for every $s\in U$. Then
--
--   $$\sum_{s\in U}\mathrm{count}(s)^2\le M\sum_{s\in U}\mathrm{count}(s)\le M\,|A|\,|B|.$$
--
--   In case 2 of Lemma 4.3, $U$ is the set of unmarked values, which are light with $M=n^{\delta}\log^2 n$. This bounds the number of ordered pairs $(a,b),(a',b')$ with a common unmarked sum by $n^{2+\delta}\log^2 n$, so after the factor $2/L$ for $a,a'$ landing in the same part, the contribution is at most $2n^{2+\delta}\log^2 n/L$.
--
--   **Formalization Note** The light-value threshold $M$ is a natural number; the second inequality uses that pairs with distinct sums are distinct.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.3, case 2, p.11

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Lemma 4.3, case 2, p.11: if every value `s ∈ U` is light,
`count(s) = |{a ∈ A : s - a ∈ B}| ≤ M`, then `∑_{s ∈ U} count(s)² ≤ M · ∑_s count(s) ≤ M |A| |B|`. -/
theorem light_sq_sum (A B U : Finset ℤ) (M : ℕ)
    (hM : ∀ s ∈ U, (A.filter (fun a => s - a ∈ B)).card ≤ M) :
    ∑ s ∈ U, (A.filter (fun a => s - a ∈ B)).card ^ 2 ≤ M * (A.card * B.card) := by sorry

end RecoveryStorage3SUM.Tradeoff
