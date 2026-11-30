-- Prove2me | Theorems.hex_9a.hex_cf.Thm_RecoveryStorage3SUM_Tradeoff_count_total
-- name    : RecoveryStorage3SUM.Tradeoff.count_total
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:05:31.516565+00:00
-- url     : https://prove2.me/theorems/9acfa2a8-7dd3-5c1f-9264-dc4dbae068fe
-- title:
--   $\sum_{s\in A+B}\mathrm{count}(s)=|A||B|$
-- statement:
--   Total representation count, used in Lemma 4.6 (p.12) and Lemma 4.3 (p.11).
--
--   Let $A,B\subseteq\mathbb Z$ be finite, and for $s\in\mathbb Z$ let $\mathrm{count}(s)=|\{(a,b)\in A\times B:\ a+b=s\}|$ be the number of representations of $s$ as a sum. Then
--
--   $$\sum_{s\in A+B}\mathrm{count}(s)=|A|\cdot|B|.$$
--
--   In particular $\sum_s\mathrm{count}(s)\le n^2$ when $|A|,|B|\le n$. The proof of Lemma 4.6 uses exactly this to bound the expected number of unmarked pairs with sum $s\ne c$ congruent to $c$ by $O(n^\delta/\log^2 n)$. The proof of Lemma 4.3 (case 2) uses it as well.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.2, proof of Lemma 4.6 ('As sum_s count(s) <= n^2'), p.12; proof of Lemma 4.3 case 2, p.11

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

open Pointwise in
/-- Lemma 4.6 (and Lemma 4.1), pp.10–12: the representation counts
`count(s) = |{(a, b) ∈ A × B : a + b = s}|` sum, over `s ∈ A + B`, to `|A| |B|`; in particular
`∑_s count(s) ≤ n²` when `|A|, |B| ≤ n`. -/
theorem count_total (A B : Finset ℤ) :
    ∑ s ∈ A + B, ((A ×ˢ B).filter (fun x => x.1 + x.2 = s)).card = A.card * B.card := by sorry

end RecoveryStorage3SUM.Tradeoff
