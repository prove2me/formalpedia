-- Prove2me | Theorems.hex_d9.hex_ca.Thm_RecoveryStorage3SUM_Tradeoff_expansion_reads_refined
-- name    : RecoveryStorage3SUM.Tradeoff.expansion_reads_refined
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:37:15.759134+00:00
-- url     : https://prove2.me/theorems/d9cacb86-b2ae-549f-8268-e91c8ffd22f8
-- title:
--   Lemma 4.8 refined: reads $\le|M_r|+\min(|\widehat A|,\mathrm{count}(c))$
-- statement:
--   A refined form of the counting bound in Lemma 4.8 (p.12).
--
--   Let $A,B\subseteq\mathbb Z$ be finite, let $S\subseteq A\times B$ be the set of pairs read by the expansion, let $\widehat A\subseteq\mathbb Z$, let $M_r\subseteq\mathbb Z^2$, and let $c\in\mathbb Z$ be the target. Assume:
--
--   1. every read pair $(a,b)\in S$ has $a\in\widehat A$;
--   2. every read pair either belongs to $M_r$ or satisfies $a+b=c$.
--
--   Then
--
--   $$|S|\ \le\ |M_r|+\min\bigl(|\widehat A|,\ \mathrm{count}_{A\times B}(c)\bigr),\qquad \mathrm{count}_{A\times B}(c)=\bigl|\{(a,b)\in A\times B:\ a+b=c\}\bigr| .$$
--
--   In a clean run both assumptions hold. Together with $|\widehat A|\le|M_r|$ (Observation 4.5), this recovers the bound $2|M_r|$ of Lemma 4.8, and it improves the bound to $|M_r|+\mathrm{count}(c)$ when the target has few representations.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.2, Lemma 4.8 (if a+b is marked then, the run being clean for c, a+b=c, so there are at most |Â| such pairs), p.12; refinement by count(c)

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Refined counting bound for Lemma 4.8 (p.12): if every pair read by the expansion lies in
`A × B`, has first coordinate in `Â`, and is in `M_r` or sums to the target `c`, then the number of
read pairs is at most `|M_r| + min(|Â|, count_{A×B}(c))`, where `count_{A×B}(c)` is the number of
pairs of `A × B` summing to `c`. -/
theorem expansion_reads_refined (A B : Finset ℤ) (S M : Finset (ℤ × ℤ)) (Ahat : Finset ℤ)
    (c : ℤ) (hSAB : S ⊆ A ×ˢ B) (hS : ∀ x ∈ S, x.1 ∈ Ahat)
    (hsplit : ∀ x ∈ S, x ∈ M ∨ x.1 + x.2 = c) :
    S.card ≤ M.card + min Ahat.card ((A ×ˢ B).filter (fun x => x.1 + x.2 = c)).card := by sorry

end RecoveryStorage3SUM.Tradeoff
