-- Prove2me | Theorems.hex_5b.hex_e3.Thm_RecoveryStorage3SUM_Tradeoff_same_part_general
-- name    : RecoveryStorage3SUM.Tradeoff.same_part_general
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:34:15.432982+00:00
-- url     : https://prove2.me/theorems/5be3d6de-8528-58d3-81c8-b5ff60a57bcf
-- title:
--   Lemma 4.3 fact (a), generalized: parts of size $\le m$ give $\le |S|(m-1)$ same-part pairs
-- statement:
--   Same-part pairs in an arbitrary partition. This generalizes fact (a) in the proof of Lemma 4.3 (p.11).
--
--   Let $S$ be a finite set and $\pi:S\to\beta$ any map, viewed as a partition of $S$ into the parts $S_b=\{y\in S:\pi(y)=b\}$. If every part has at most $m$ elements, then
--
--   $$\bigl|\{(x,y)\in S\times S:\ x\ne y,\ \pi(x)=\pi(y)\}\bigr|\ \le\ |S|\,(m-1).$$
--
--   Equivalently, if two distinct elements are placed in a uniformly random ordered pair of distinct positions of $S$, they land in the same part with probability at most $(m-1)/(|S|-1)$.
--
--   Fact (a) of Lemma 4.3 is the balanced case. There, $A$ with $n=Ls$ elements is split into $L$ parts of size $s$, so $m=s$ and $\Pr[\text{same part}]\le(s-1)/(n-1)\le1/L\le2/L$. The general statement uses only an upper bound on the part sizes. It therefore covers partitions that are only approximately balanced, for example when $L$ does not divide $n$, which the paper sets aside by assuming for simplicity that $L$ divides $n$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.3, fact (a) ('If a != a' then the probability both a, a' belong to the same set is at most 2/L'), p.11, and Section 3 ('assuming for simplicity that L divides n'), p.6; generalized to arbitrary partitions with part sizes at most m

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Generalization of fact (a) in the proof of Lemma 4.3, p.11, to arbitrary (not necessarily
balanced) partitions: if `π` splits a finite set `S` into parts `S ∩ π⁻¹(b)` of size at most `m`,
then at most `|S| (m - 1)` ordered pairs `(x, y)` of distinct elements of `S` lie in a common part.
So for two distinct elements in a uniformly random ordered pair of distinct positions,
`Pr[same part] ≤ (m - 1)/(|S| - 1)`. -/
theorem same_part_general {α β : Type} [DecidableEq α] [DecidableEq β] (S : Finset α) (π : α → β)
    (m : ℕ) (hm : ∀ b, (S.filter (fun y => π y = b)).card ≤ m) :
    ((S ×ˢ S).filter (fun x => x.1 ≠ x.2 ∧ π x.1 = π x.2)).card ≤ S.card * (m - 1) := by sorry

end RecoveryStorage3SUM.Tradeoff
