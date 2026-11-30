-- Prove2me | Theorems.hex_c5.hex_ed.Thm_RecoveryStorage3SUM_Tradeoff_same_first_counts
-- name    : RecoveryStorage3SUM.Tradeoff.same_first_counts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:43:18.821107+00:00
-- url     : https://prove2.me/theorems/c5ed5690-9cb2-50eb-a96f-ff5f08cfbb86
-- title:
--   Lemma 4.3, cases 1 and 3: $|A||B|$ and $|A||B|^2$ ordered pairs with $a=a'$
-- statement:
--   Counting in cases 1 and 3 of the proof of Lemma 4.3 (load expectation), p.11.
--
--   Let $A,B\subseteq\mathbb Z$ be finite. Consider ordered pairs $\bigl((a,b),(a',b')\bigr)$ of elements of $A\times B$. Then:
--
--   1. (case 1) the pairs with $a=a'$ and $a+b=a'+b'$, which forces $b=b'$, number exactly
--   $$|A|\,|B|\ \ (\le n^2);$$
--   2. (case 3) the pairs with $a=a'$ are determined by the triple $(a,b,b')$ and number exactly
--   $$|A|\,|B|^2\ \ (\le n^3).$$
--
--   In case 1 every such pair is counted in $\sum_{i,r}d_{i,r}^2$, contributing at most $n^2$. In case 3, each pair with $a+b\ne a'+b'$ contributes only when $b\equiv_p b'$, which happens with probability $O(1/(n^{2-\delta}\log^2 n))$; with at most $n^3$ such pairs, this gives the contribution $O(n^{1+\delta}/\log^2 n)$.
--
--   **Formalization Note** The ordered pairs are elements of $(A\times B)\times(A\times B)$ in Lean.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.3, cases 1 and 3, p.11

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Lemma 4.3, cases 1 and 3, p.11: among ordered pairs `(a, b), (a', b')` of `A × B`,
those with `a = a'` and `a + b = a' + b'` (hence `b = b'`) number exactly `|A| |B|` (at most `n²`),
and those with `a = a'` are determined by a triple `(a, b, b')` and number `|A| |B|²`
(at most `n³`). -/
theorem same_first_counts (A B : Finset ℤ) :
    (((A ×ˢ B) ×ˢ (A ×ˢ B)).filter
        (fun x => x.1.1 = x.2.1 ∧ x.1.1 + x.1.2 = x.2.1 + x.2.2)).card = A.card * B.card ∧
      (((A ×ˢ B) ×ˢ (A ×ˢ B)).filter (fun x => x.1.1 = x.2.1)).card = A.card * B.card ^ 2 := by sorry

end RecoveryStorage3SUM.Tradeoff
