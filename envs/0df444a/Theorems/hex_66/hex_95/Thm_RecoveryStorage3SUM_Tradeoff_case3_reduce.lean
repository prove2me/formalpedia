-- Prove2me | Theorems.hex_66.hex_95.Thm_RecoveryStorage3SUM_Tradeoff_case3_reduce
-- name    : RecoveryStorage3SUM.Tradeoff.case3_reduce
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:44:33.260543+00:00
-- url     : https://prove2.me/theorems/6695e4ad-4e0f-5089-a0fb-ef796d54c3f4
-- title:
--   Lemma 4.3, case 3: $a+b\equiv_p a+b'$, $a+b\ne a+b'$ iff $b\equiv_p b'$, $b\ne b'$
-- statement:
--   Case 3 of the proof of Lemma 4.3, Section 4.1, p.11.
--
--   For all integers $p,a,b,b'$,
--
--   $$\bigl(a+b\equiv a+b'\ (\mathrm{mod}\ p)\ \text{and}\ a+b\ne a+b'\bigr)\iff\bigl(b\equiv b'\ (\mathrm{mod}\ p)\ \text{and}\ b\ne b'\bigr).$$
--
--   In Lemma 4.3, $\sum_{i,r}d_{i,r}^2$ counts ordered pairs $(a,b),(a',b')$ in a common set with congruent unmarked sums. Case 3 concerns $a=a'$ and $a+b\ne a'+b'$. The equivalence shows that such an ordered pair is a triple $(a,b,b')$ with $b\ne b'$ and $b\equiv_p b'$. By Lemma 2.2 the congruence holds with probability $O(1/(n^{2-\delta}\log^2 n))$. Since there are at most $n^3$ triples, the case contributes $O(n^{1+\delta}/\log^2 n)$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.3, case 3 ('a = a' and a+b != a'+b': hence b = b' mod p'), p.11

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Lemma 4.3, case 3, p.11: for ordered pairs `(a, b), (a, b')` with the same first
coordinate, `a + b ≡ a + b' (mod p)` and `a + b ≠ a + b'` hold iff `b ≡ b' (mod p)` and `b ≠ b'`;
so such an ordered pair is a triple `(a, b, b')` with `b ≡_p b'`. -/
theorem case3_reduce (p a b b' : ℤ) :
    ((a + b) % p = (a + b') % p ∧ a + b ≠ a + b') ↔ (b % p = b' % p ∧ b ≠ b') := by sorry

end RecoveryStorage3SUM.Tradeoff
