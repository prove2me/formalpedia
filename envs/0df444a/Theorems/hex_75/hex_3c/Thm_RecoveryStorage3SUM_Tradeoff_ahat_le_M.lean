-- Prove2me | Theorems.hex_75.hex_3c.Thm_RecoveryStorage3SUM_Tradeoff_ahat_le_M
-- name    : RecoveryStorage3SUM.Tradeoff.ahat_le_M
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:24:41.47413+00:00
-- url     : https://prove2.me/theorems/753c7b49-4c9f-5ff5-ba8d-5d261f848d5c
-- title:
--   Observation 4.5: $|\hat A|\le|M_r|$
-- statement:
--   Observation 4.5 (consequence), Section 4.2, p.12.
--
--   Let $\hat A\subseteq\mathbb Z$ be finite and let $M_r$ be a finite set of integer pairs. Suppose every element of $\hat A$ is a first coordinate of some pair of $M_r$, i.e. for every $a\in\hat A$ there is $b$ with $(a,b)\in M_r$. Then
--
--   $$\hat A\subseteq\{a:(a,b)\in M_r\}\qquad\text{and}\qquad|\hat A|\le|M_r|.$$
--
--   Observation 4.5 states that every point entering $\hat A$ is a first coordinate of a pair of $M_r$. The resulting bound $|\hat A|\le|M_r|$ is used in Lemma 4.8 (the expansion reads at most $2|M_r|$ values) and in Lemma 4.7 (at most $|M_r|$ first coordinates occur in $M_r$).
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.2, Observation 4.5 and its use in Lemma 4.8, p.12

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Observation 4.5 (consequence), p.12: every element of `Â` is a first coordinate of some pair
of `M_r`; hence `Â` is contained in the set of first coordinates of `M_r`, and `|Â| ≤ |M_r|`. -/
theorem ahat_le_M (Ahat : Finset ℤ) (M : Finset (ℤ × ℤ))
    (hA : ∀ a ∈ Ahat, ∃ b : ℤ, (a, b) ∈ M) :
    Ahat ⊆ M.image Prod.fst ∧ Ahat.card ≤ M.card := by sorry

end RecoveryStorage3SUM.Tradeoff
