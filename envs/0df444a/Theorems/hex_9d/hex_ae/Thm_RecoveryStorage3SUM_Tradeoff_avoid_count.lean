-- Prove2me | Theorems.hex_9d.hex_ae.Thm_RecoveryStorage3SUM_Tradeoff_avoid_count
-- name    : RecoveryStorage3SUM.Tradeoff.avoid_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:27:21.742285+00:00
-- url     : https://prove2.me/theorems/9dae0183-bbb7-52a1-b575-987672c91d83
-- title:
--   Lemma 4.1: $m$-subsets of $A$ missing $W$ number $\binom{|A\setminus W|}{m}$
-- statement:
--   Counting the samples that miss a heavy value, proof of Lemma 4.1, Section 4.1, p.10.
--
--   Let $A,W\subseteq\mathbb Z$ be finite and $m\in\mathbb N$. The number of $m$-element subsets $R\subseteq A$ with $R\cap W=\emptyset$ is
--
--   $$\bigl|\{R\subseteq A:\ |R|=m,\ R\cap W=\emptyset\}\bigr|=\binom{|A\setminus W|}{m}.$$
--
--   In Lemma 4.1, $W=\{a\in A:\ c-a\in B\}$ is the set of $\mathrm{count}(c)$ witnesses of a heavy value $c$, and $c$ is marked iff the random sample $R$ (a uniform subset of $A$ of size $|R|$) meets $W$. Hence
--
--   $$\Pr[c\text{ unmarked}]=\binom{n-\mathrm{count}(c)}{|R|}\Big/\binom{n}{|R|},$$
--
--   which the proof bounds by $(1-\mathrm{count}(c)/n)^{|R|}$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.1 ('Since R is a uniformly random subset of A of size |R|, the probability that it contains none of them ...'), p.10

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Lemma 4.1, p.10: the `m`-subsets `R ⊆ A` containing none of the witnesses
`W = {a ∈ A : c - a ∈ B}` of a heavy value `c` are exactly the `m`-subsets of `A \ W`; there are
`C(|A \ W|, m)` of them, so a uniform `m`-subset misses `W` with probability `C(|A \ W|, m) / C(|A|, m)`. -/
theorem avoid_count (A W : Finset ℤ) (m : ℕ) :
    ((A.powersetCard m).filter (fun R => Disjoint R W)).card = (A \ W).card.choose m := by sorry

end RecoveryStorage3SUM.Tradeoff
