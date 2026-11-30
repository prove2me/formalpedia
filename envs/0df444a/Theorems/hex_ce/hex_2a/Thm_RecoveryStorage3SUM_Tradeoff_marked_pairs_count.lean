-- Prove2me | Theorems.hex_ce.hex_2a.Thm_RecoveryStorage3SUM_Tradeoff_marked_pairs_count
-- name    : RecoveryStorage3SUM.Tradeoff.marked_pairs_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:08:18.527035+00:00
-- url     : https://prove2.me/theorems/ce2a0c95-1bad-5363-ac58-8b11f76fc2f5
-- title:
--   Section 3.1: $\#\{\text{marked pairs}\}=\sum_{c\in C^\star}\mathrm{count}(c)$
-- statement:
--   The number of marked pairs, from Section 3.1 ('a pair $(a,b)\in A\times B$ is denoted marked or unmarked according to its sum $a+b$'), p.6.
--
--   Let $A,B,C^\star\subseteq\mathbb Z$ be finite, and for $c\in\mathbb Z$ let $\mathrm{count}(c)=|\{(a,b)\in A\times B: a+b=c\}|=|\{a\in A: c-a\in B\}|$. Then
--
--   $$\bigl|\{(a,b)\in A\times B:\ a+b\in C^\star\}\bigr|=\sum_{c\in C^\star}\mathrm{count}(c).$$
--
--   A pair is marked exactly when its sum is a marked value, so the marked pairs split according to their sum, and the pairs with sum $c$ number $\mathrm{count}(c)$. The marked pairs are the ones diverted to the label range $[p,2p)$ by the padded maps $G^{(k)}_i$. The remaining, unmarked pairs form the classes $M_r$ that the FN structures invert.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 3.1 ('A value c is marked if c ∈ C* and unmarked otherwise, and a pair (a,b) ∈ A×B is denoted marked or unmarked according to its sum a+b'), p.6; count(c) defined in Section 2, p.6

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 3.1, p.6 ("a pair `(a, b) ∈ A × B` is denoted marked or unmarked according to its
sum `a + b`"): the number of marked pairs is the sum of `count(c) = |{a ∈ A : c - a ∈ B}|` over
the marked values `c ∈ C⋆`. -/
theorem marked_pairs_count (A B Cs : Finset ℤ) :
    ((A ×ˢ B).filter (fun x => x.1 + x.2 ∈ Cs)).card =
      ∑ c ∈ Cs, (A.filter (fun a => c - a ∈ B)).card := by sorry

end RecoveryStorage3SUM.Tradeoff
