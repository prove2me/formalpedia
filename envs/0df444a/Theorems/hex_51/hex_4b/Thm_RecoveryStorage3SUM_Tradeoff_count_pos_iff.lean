-- Prove2me | Theorems.hex_51.hex_4b.Thm_RecoveryStorage3SUM_Tradeoff_count_pos_iff
-- name    : RecoveryStorage3SUM.Tradeoff.count_pos_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:34:29.040224+00:00
-- url     : https://prove2.me/theorems/514b6b7c-04f8-5cc6-97cc-600df18f8383
-- title:
--   Section 2: $\mathrm{count}_{A'\times B'}(c)>0$ iff $c\in A'+B'$; monotone in $A',B'$
-- statement:
--   Answers are determined by the restricted count, Section 2 (Preliminaries), p.5.
--
--   Let $A,B\subseteq\mathbb Z$ be finite, let $A'\subseteq A$ and $B'\subseteq B$ be the query subsets, and let $c$ be a target. With $\mathrm{count}_{X\times Y}(c)=|\{(a,b)\in X\times Y:\ a+b=c\}|$:
--
--   1. $\mathrm{count}_{A'\times B'}(c)>0$ if and only if there are $a\in A'$ and $b\in B'$ with $a+b=c$;
--   2. $\mathrm{count}_{A'\times B'}(c)\le\mathrm{count}(c)=\mathrm{count}_{A\times B}(c)$.
--
--   Part 1 says the correct answer to the preprocessed-3SUM query for $c$ is $\texttt{yes}$ exactly when $\mathrm{count}_{A'\times B'}(c)>0$. This is the quantity the query procedure estimates by $z_j(c)$ (Claim 4.9). Part 2 relates the query-time count to the preprocessing-time counts used for the heavy/light classification.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 2 (definition of count and count_{XxY}), p.5; Section 1 problem statement, p.1

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 2 (Preliminaries), p.5: `count_{A'×B'}(c) = |{(a, b) ∈ A' × B' : a + b = c}|` is positive
iff the query `c` has a solution `a + b = c` with `a ∈ A'`, `b ∈ B'` (so the correct answer is `yes`
iff `count_{A'×B'}(c) > 0`), and `count_{A'×B'}(c) ≤ count(c)` for `A' ⊆ A`, `B' ⊆ B`. -/
theorem count_pos_iff (A B A' B' : Finset ℤ) (hA : A' ⊆ A) (hB : B' ⊆ B) (c : ℤ) :
    (0 < ((A' ×ˢ B').filter (fun x => x.1 + x.2 = c)).card ↔ ∃ a ∈ A', ∃ b ∈ B', a + b = c) ∧
    ((A' ×ˢ B').filter (fun x => x.1 + x.2 = c)).card ≤
      ((A ×ˢ B).filter (fun x => x.1 + x.2 = c)).card := by sorry

end RecoveryStorage3SUM.Tradeoff
