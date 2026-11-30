-- Prove2me | Theorems.hex_c8.hex_51.Thm_RecoveryStorage3SUM_Tradeoff_class_split_bound
-- name    : RecoveryStorage3SUM.Tradeoff.class_split_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:37:01.890029+00:00
-- url     : https://prove2.me/theorems/c851f1f4-5885-5e8a-9fcf-d62784ad075a
-- title:
--   Lemma 4.6: $|M_r|\le 2\theta$ from the two parts
-- statement:
--   Combining the two parts of Lemma 4.6, Section 4.2, p.12.
--
--   Let $M$ be a finite set of integer pairs (the set $M_r$ of unmarked pairs in the class of $r=c\bmod p$), let $c\in\mathbb Z$, and let $\theta\in\mathbb N$. If
--
--   $$|\{x\in M:\ x_1+x_2=c\}|\le\theta\qquad\text{and}\qquad|\{x\in M:\ x_1+x_2\ne c\}|\le\theta,$$
--
--   then $|M|\le2\theta$.
--
--   The proof of Lemma 4.6 splits $M_r$ according to whether a pair sums to $c$. The first part is at most $n^\delta\log^2 n$ deterministically (unmarked values are light). The second part exceeds $n^\delta\log^2 n$ with probability $O(1/\log^4 n)$ by Markov's inequality. Combining both parts with $\theta=n^\delta\log^2 n$ gives $|M_r|\le2n^\delta\log^2 n$ outside an event of probability $O(1/\log n)$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.2, proof of Lemma 4.6 ('Split M_r according to whether a pair sums to c ... The lemma is obtained by combining both parts'), p.12

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Lemma 4.6, final step, p.12 ("The lemma is obtained by combining both parts"): if the
pairs of `M_r` summing to `c` and those summing to other values each number at most
`θ = n^δ log² n`, then `|M_r| ≤ 2θ`. -/
theorem class_split_bound (M : Finset (ℤ × ℤ)) (c : ℤ) (θ : ℕ)
    (h1 : (M.filter (fun x => x.1 + x.2 = c)).card ≤ θ)
    (h2 : (M.filter (fun x => x.1 + x.2 ≠ c)).card ≤ θ) :
    M.card ≤ 2 * θ := by sorry

end RecoveryStorage3SUM.Tradeoff
