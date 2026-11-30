-- Prove2me | Theorems.hex_d8.hex_50.Thm_RecoveryStorage3SUM_Tradeoff_same_sum_pairs
-- name    : RecoveryStorage3SUM.Tradeoff.same_sum_pairs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:44:42.89302+00:00
-- url     : https://prove2.me/theorems/d8501f65-ed75-573d-a8b7-ab6859fe3f9b
-- title:
--   Lemma 4.3, case 2: ordered pairs with common sum $s$ number $\mathrm{count}(s)^2$
-- statement:
--   Ordered pairs with a common sum, proof of Lemma 4.3 (case 2), Section 4.1, p.11.
--
--   Let $P$ be a finite set of integer pairs (for instance $A\times B$) and $s\in\mathbb Z$. Then
--
--   $$\bigl|\{((a,b),(a',b'))\in P\times P:\ a+b=s,\ a'+b'=s\}\bigr|=\bigl|\{(a,b)\in P:\ a+b=s\}\bigr|^2.$$
--
--   With $P=A\times B$ the right side is $\mathrm{count}(s)^2$. In case 2 of Lemma 4.3 the two pairs sum to a common unmarked value $s$, and the paper notes that "for fixed $s$ the number of ordered pairs is $\mathrm{count}(s)^2$". Summing over unmarked $s$ and using that unmarked values are light then bounds the case-2 contribution by $(2/L)\cdot n^\delta\log^2 n\cdot n^2\le n^2/3$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.3, case 2 ('for fixed s the number of ordered pairs is count(s)^2'), p.11

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Lemma 4.3, case 2, p.11: "for fixed `s` the number of ordered pairs is `count(s)²`" —
the ordered pairs `((a, b), (a', b'))` of pairs of `P` with `a + b = a' + b' = s` number
`|{x ∈ P : x₁ + x₂ = s}|²`. -/
theorem same_sum_pairs (P : Finset (ℤ × ℤ)) (s : ℤ) :
    ((P ×ˢ P).filter (fun x => x.1.1 + x.1.2 = s ∧ x.2.1 + x.2.2 = s)).card =
      (P.filter (fun x => x.1 + x.2 = s)).card ^ 2 := by sorry

end RecoveryStorage3SUM.Tradeoff
