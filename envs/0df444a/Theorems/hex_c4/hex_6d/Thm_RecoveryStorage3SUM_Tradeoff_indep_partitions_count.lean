-- Prove2me | Theorems.hex_c4.hex_6d.Thm_RecoveryStorage3SUM_Tradeoff_indep_partitions_count
-- name    : RecoveryStorage3SUM.Tradeoff.indep_partitions_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:43:14.591714+00:00
-- url     : https://prove2.me/theorems/c46d8f84-03bf-5dcc-a24e-082db88ca2a7
-- title:
--   Lemma 4.7: $3^K|\mathrm{Bad}^K|\le 2^K|S^K|$ for $K$ independent partitions
-- statement:
--   Independent partitions in counting form, proof of Lemma 4.7, Section 4.2, p.12.
--
--   Let $S$ be a finite set of equally likely outcomes of one random partition, and let $\mathrm{Bad}\subseteq S$ be the outcomes in which a fixed first coordinate $a$ is not isolated. Suppose $3|\mathrm{Bad}|\le2|S|$, i.e. $a$ is isolated with probability at least $1/3$. Then for every $K$, $\mathrm{Bad}^K\subseteq S^K$ and
--
--   $$3^K\,|\mathrm{Bad}^K|\le2^K\,|S^K|.$$
--
--   The $K$ partitions are drawn independently, so their joint outcome is uniform on $S^K$. The event that $a$ is isolated in none of them is $\mathrm{Bad}^K$, and the inequality says it has probability at most $(2/3)^K$, as used in the proof of Lemma 4.7.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.2, proof of Lemma 4.7 ('a is isolated in a fixed partition with probability at least 1/3. The K partitions are drawn independently, so w.h.p a is isolated in some partition'), p.12

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Lemma 4.7, independence step in counting form, p.12: if among the equally likely
outcomes `S` of one partition at most a `2/3` fraction `Bad` leaves `a` non-isolated
(`3 |Bad| ≤ 2 |S|`), then among the `K`-tuples of independent partitions, those leaving `a`
non-isolated in every coordinate are a `(2/3)^K` fraction at most:
`3^K · |Bad^K| ≤ 2^K · |S^K|`. -/
theorem indep_partitions_count {α : Type} [DecidableEq α] (S Bad : Finset α) (K : ℕ)
    (hB : Bad ⊆ S) (h : 3 * Bad.card ≤ 2 * S.card) :
    Fintype.piFinset (fun _ : Fin K => Bad) ⊆ Fintype.piFinset (fun _ : Fin K => S) ∧
    3 ^ K * (Fintype.piFinset (fun _ : Fin K => Bad)).card ≤
      2 ^ K * (Fintype.piFinset (fun _ : Fin K => S)).card := by sorry

end RecoveryStorage3SUM.Tradeoff
