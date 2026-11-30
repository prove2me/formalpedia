-- Prove2me | Theorems.hex_cc.hex_8c.Thm_RecoveryStorage3SUM_Tradeoff_expansion_reads
-- name    : RecoveryStorage3SUM.Tradeoff.expansion_reads
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:40:08.611527+00:00
-- url     : https://prove2.me/theorems/cc8c8ab3-09c7-5d7a-b3f4-f79f01644a98
-- title:
--   Lemma 4.8: the expansion reads at most $2|M_r|$ pairs
-- statement:
--   Proof of Lemma 4.8 (expansion work cap), p.12.
--
--   Fix a target $c$ and a clean run. Let $\widehat A\subseteq\mathbb Z$ be the set of discovered first coordinates, let $M=M_r\subseteq\mathbb Z^2$ be the set of unmarked pairs in the residue class $r$, and let $S\subseteq\mathbb Z^2$ be the set of pairs $(a,b)$ read by the expansion. Suppose that
--
--   1. every read pair has its first coordinate in $\widehat A$;
--   2. every read pair either lies in $M$ (its sum is unmarked) or sums to $c$ (its sum is marked, and the run is clean for $c$);
--   3. $|\widehat A|\le|M|$ (Observation 4.5).
--
--   Then
--
--   $$|S|\le2|M|.$$
--
--   With $|M_r|\le2n^{\delta}\log^2 n$ this gives at most $4n^{\delta}\log^2 n\le L$ entries read, so the reading cap of Algorithm 2 never stops the expansion.
--
--   **Formalization Note** A pair summing to $c$ is determined by its first coordinate, which is how the marked-sum pairs are bounded by $|\widehat A|$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.2, proof of Lemma 4.8, p.12

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Lemma 4.8, p.12: every pair `(a, b)` read by the expansion has `a ∈ Â`, and is either in
`M_r` (unmarked sum) or sums to the target `c` (marked sum, clean run). If `|Â| ≤ |M_r|`
(Observation 4.5), then at most `2 |M_r|` pairs are read. -/
theorem expansion_reads (S M : Finset (ℤ × ℤ)) (Ahat : Finset ℤ) (c : ℤ)
    (hS : ∀ x ∈ S, x.1 ∈ Ahat) (hsplit : ∀ x ∈ S, x ∈ M ∨ x.1 + x.2 = c)
    (hA : Ahat.card ≤ M.card) :
    S.card ≤ 2 * M.card := by sorry

end RecoveryStorage3SUM.Tradeoff
