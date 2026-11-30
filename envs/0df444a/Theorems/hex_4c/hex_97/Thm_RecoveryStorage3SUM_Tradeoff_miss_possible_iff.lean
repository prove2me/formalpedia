-- Prove2me | Theorems.hex_4c.hex_97.Thm_RecoveryStorage3SUM_Tradeoff_miss_possible_iff
-- name    : RecoveryStorage3SUM.Tradeoff.miss_possible_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:46:50.992263+00:00
-- url     : https://prove2.me/theorems/4c97b087-4ba3-5a96-91bf-035fcf1f15b5
-- title:
--   Lemma 4.1, converse side: an $m$-sample can miss $W$ iff $m\le|A\setminus W|$
-- statement:
--   When a sample can miss all witnesses. This is the converse side of Lemma 4.1 (p.10) and the reason for the verification step in line 2 of Algorithm 1 (p.7).
--
--   Let $A$ and $W$ be finite sets of integers and $m\ge0$. There is an $m$-element subset $R\subseteq A$ disjoint from $W$ if and only if
--
--   $$m\ \le\ |A\setminus W| .$$
--
--   In the paper, $W=\{a\in A:c-a\in B\}$ is the set of the $\mathrm{count}(c)$ witnesses of a value $c$, so $c$ is marked ($c\in C^\star=R+B$) exactly when $R$ meets $W$. The statement says that a uniformly random sample $R$ of size $m$ leaves $c$ unmarked with positive probability unless $m>n-\mathrm{count}(c)$. For the paper's choice $|R|=3n^{1-\delta}$ this is the generic situation. So Lemma 4.1 can only assert that heavy values are marked with high probability. This is why Algorithm 1 checks explicitly (line 2) that every heavy value is marked, and fails otherwise.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, Lemma 4.1 ('With high probability over the choice of R, every heavy value is marked'), p.10, and Algorithm 1, line 2 ('if some c with count(c) >= n^delta log^2 n has c not in C* then return failure'), p.7

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Converse side of Lemma 4.1, p.10, and the reason for the verification in line 2 of
Algorithm 1, p.7: an `m`-subset `R ⊆ A` missing the witness set `W = {a ∈ A : c - a ∈ B}` of a
value `c` exists if and only if `m ≤ |A \ W|`. So unless the sample is larger than the number of
non-witnesses, a heavy value is left unmarked with positive probability, and the marking of
heavy values can only hold with high probability, not surely. -/
theorem miss_possible_iff (A W : Finset ℤ) (m : ℕ) :
    (∃ R ⊆ A, R.card = m ∧ Disjoint R W) ↔ m ≤ (A \ W).card := by sorry

end RecoveryStorage3SUM.Tradeoff
