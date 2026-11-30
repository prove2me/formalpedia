-- Prove2me | Theorems.hex_5a.hex_40.Thm_RecoveryStorage3SUM_Tradeoff_balanced_part_sizes
-- name    : RecoveryStorage3SUM.Tradeoff.balanced_part_sizes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:52:13.848462+00:00
-- url     : https://prove2.me/theorems/5a40aaba-41cc-5ed7-8eb1-26f1b478da09
-- title:
--   Sections 3–3.1: a balanced partition has $Lm=|A|$ and $L|A_i\times B|=|A||B|$
-- statement:
--   Sizes in a balanced partition, from Section 3 ('assuming for simplicity that $L$ divides $n$'), p.6, and Section 3.1 ('The set $A$ is randomly partitioned into $L$ equal sized sets'), p.7.
--
--   Let $A\subseteq\mathbb Z$ be finite and let $A=A_0\cup\dots\cup A_{L-1}$ be a partition into pairwise disjoint parts, all of the same size $m$. Let $B\subseteq\mathbb Z$ be finite. Then
--
--   $$L\,m=|A|,\qquad L\,|A_i\times B|=|A|\,|B|\quad\text{for every } i\in[L].$$
--
--   With $|A|=|B|=n$, each part has $n/L$ elements and the domain $A_i\times B$ of the map $g^{(k)}_i$ has $n^2/L$ pairs. These are identified with the first $n^2/L\le p$ points of $[2p]$ in the definition of the padded self-map $G^{(k)}_i$ (Section 4.1).
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 3 ('we set L := 6 n^delta log^2 n ... assuming for simplicity that L divides n'), p.6; Section 3.1 ('The set A is randomly partitioned into L equal sized sets'), p.7; Section 4.1 ('A_i^(k) × B are identified with the first n^2/L points of [2p]'), p.10

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Sections 3 and 3.1, pp.6–7 ("A is randomly partitioned into L equal sized sets", "assuming
for simplicity that L divides n"): if `A` is partitioned into `L` pairwise disjoint parts of
common size `m`, then `L m = |A|`, and each domain `A_i × B` has `L |A_i × B| = |A| |B|`
elements (that is, `n²/L` when `|A| = |B| = n`). -/
theorem balanced_part_sizes (L m : ℕ) (part : Fin L → Finset ℤ) (A B : Finset ℤ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (part i) (part j))
    (hunion : Finset.univ.biUnion part = A) (hsize : ∀ i, (part i).card = m) :
    L * m = A.card ∧ ∀ i, L * (part i ×ˢ B).card = A.card * B.card := by sorry

end RecoveryStorage3SUM.Tradeoff
