-- Prove2me | Theorems.hex_99.hex_9b.Thm_RecoveryStorage3SUM_Tradeoff_loads_sum_parts
-- name    : RecoveryStorage3SUM.Tradeoff.loads_sum_parts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:58:34.005346+00:00
-- url     : https://prove2.me/theorems/999b2066-15b8-55d2-97f8-6e4609d38934
-- title:
--   Section 3.1: $\sum_{i\in[L]}d_{i,r}=|M_r|$
-- statement:
--   The loads of one partition add up to the size of the unmarked class, from Section 3.1 ('Per run: partitions and FN structures'), p.7.
--
--   Let $A=A_0\cup A_1\cup\dots\cup A_{L-1}$ be a partition of a finite set $A\subseteq\mathbb Z$ into pairwise disjoint parts. Let $B\subseteq\mathbb Z$ be finite, let $C^\star\subseteq\mathbb Z$ be the marked set, and let $p,r\in\mathbb Z$. Define the loads and the unmarked class
--
--   $$d_{i,r}=\bigl|\{(a,b)\in A_i\times B:\ a+b\notin C^\star,\ a+b\equiv r\ (\mathrm{mod}\ p)\}\bigr|,\qquad M_r=\{(a,b)\in A\times B:\ a+b\notin C^\star,\ a+b\equiv r\ (\mathrm{mod}\ p)\}.$$
--
--   Then
--
--   $$\sum_{i\in[L]}d_{i,r}=|M_r| .$$
--
--   The preimage of $r$ under the map $g^{(k)}_i$ of part $i$ is $M_r\cap(A^{(k)}_i\times B)$, of size $d_{i,r}$. So the $L$ FN structures of a partition together cover each unmarked class exactly once. This is the bookkeeping behind both the load check and the recovery of $M_r$ part by part.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 3.1, definitions of M_r, g_i^(k) ('whose preimage at r is exactly M_r ∩ (A_i^(k) × B)') and the loads d_{i,r}^(k), p.7

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 3.1, p.7: for a partition `A = A_0 ∪ ⋯ ∪ A_{L-1}` into pairwise disjoint parts,
the loads `d_{i,r} = |{(a,b) ∈ A_i × B : a + b ∉ C⋆, a + b ≡ r (mod p)}|` add up over the
parts to `|M_r|`, the number of unmarked pairs of residue class `r`. -/
theorem loads_sum_parts (L : ℕ) (part : Fin L → Finset ℤ) (A B Cs : Finset ℤ) (p r : ℤ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (part i) (part j))
    (hunion : Finset.univ.biUnion part = A) :
    ∑ i, ((part i ×ˢ B).filter (fun x => x.1 + x.2 ∉ Cs ∧ (x.1 + x.2) % p = r)).card =
      ((A ×ˢ B).filter (fun x => x.1 + x.2 ∉ Cs ∧ (x.1 + x.2) % p = r)).card := by sorry

end RecoveryStorage3SUM.Tradeoff
