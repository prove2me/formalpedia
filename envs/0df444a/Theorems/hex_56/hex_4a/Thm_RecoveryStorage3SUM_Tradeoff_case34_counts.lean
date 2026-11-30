-- Prove2me | Theorems.hex_56.hex_4a.Thm_RecoveryStorage3SUM_Tradeoff_case34_counts
-- name    : RecoveryStorage3SUM.Tradeoff.case34_counts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:09:34.662276+00:00
-- url     : https://prove2.me/theorems/564aa7d5-ed05-5214-9266-960145c765e7
-- title:
--   Lemma 4.3 cases 3–4: at most $|A||B|^2$ and $(|A||B|)^2$ ordered pairs
-- statement:
--   Counting the ordered pairs of cases 3 and 4, from the proof of Lemma 4.3, Section 4.1, p.11.
--
--   Let $A,B\subseteq\mathbb Z$ be finite and let $P\subseteq A\times B$. Then
--
--   $$\bigl|\{((a,b),(a',b'))\in P\times P:\ a=a'\}\bigr|\le|A|\,|B|^2,\qquad\bigl|\{((a,b),(a',b'))\in P\times P:\ a\ne a'\}\bigr|\le(|A|\,|B|)^2 .$$
--
--   With $|A|=|B|=n$, these are the counts in the proof of Lemma 4.3:
--
--   1. in case 3 ($a=a'$), an ordered pair is determined by the triple $(a,b,b')$, of which there are at most $n^3$;
--   2. in case 4 there are at most $n^4$ ordered pairs.
--
--   Each count is then multiplied by the probability of the relevant collision event.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.3, case 3 ('Such an ordered pair is determined by a triple (a,b,b'), of which there are at most n^3') and case 4 ('There are at most n^4 ordered pairs'), p.11

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Lemma 4.3, cases 3 and 4, p.11: for `P ⊆ A × B`, an ordered pair
`((a,b),(a',b'))` with `a = a'` is determined by the triple `(a,b,b')`, so there are at most
`|A| |B|^2` of them (at most `n^3`); and there are at most `(|A| |B|)^2` ordered pairs with
`a ≠ a'` (at most `n^4`). -/
theorem case34_counts (A B : Finset ℤ) (P : Finset (ℤ × ℤ)) (hP : P ⊆ A ×ˢ B) :
    ((P ×ˢ P).filter (fun x => x.1.1 = x.2.1)).card ≤ A.card * B.card ^ 2 ∧
      ((P ×ˢ P).filter (fun x => x.1.1 ≠ x.2.1)).card ≤ (A.card * B.card) ^ 2 := by sorry

end RecoveryStorage3SUM.Tradeoff
