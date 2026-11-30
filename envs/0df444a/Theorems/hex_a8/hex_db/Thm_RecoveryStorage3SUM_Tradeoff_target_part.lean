-- Prove2me | Theorems.hex_a8.hex_db.Thm_RecoveryStorage3SUM_Tradeoff_target_part
-- name    : RecoveryStorage3SUM.Tradeoff.target_part
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:25:42.521052+00:00
-- url     : https://prove2.me/theorems/a8db8d48-55ff-5440-ac9a-298e8f39f574
-- title:
--   Lemma 4.6: pairs of $M_r$ summing to $c$ number at most $\mathrm{count}(c)$ (0 if $c$ marked)
-- statement:
--   First part of the proof of Lemma 4.6 (class size bound), p.12.
--
--   Let $A,B\subseteq\mathbb Z$ be finite, let $C^\star$ be the marked set, and let $M$ be a set of unmarked pairs: every $(a,b)\in M$ has $a\in A$, $b\in B$, and $a+b\notin C^\star$. For a target $c$, the pairs of $M$ summing to $c$ satisfy
--
--   $$\bigl|\{(a,b)\in M:a+b=c\}\bigr|\le\begin{cases}0,& c\in C^\star,\\ \mathrm{count}(c)=|\{a\in A:c-a\in B\}|,& c\notin C^\star.\end{cases}$$
--
--   Since an unmarked value is light after a successful preprocessing, the pairs of $M_r$ summing to $c$ number at most $n^{\delta}\log^2 n$. This is the first half of the bound $|M_r|\le2n^{\delta}\log^2 n$.
--
--   **Formalization Note** $M$ is any finite set of integer pairs satisfying the unmarkedness hypothesis; in the paper it is $M_r$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.2, proof of Lemma 4.6 (pairs summing to c), p.12

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Lemma 4.6, p.12: the pairs of `M_r` (unmarked pairs of `A × B`) that sum to the target
`c` contribute nothing when `c` is marked, and at most `count(c) = |{a ∈ A : c - a ∈ B}|` when `c`
is unmarked. -/
theorem target_part (A B Cstar : Finset ℤ) (M : Finset (ℤ × ℤ)) (c : ℤ)
    (hM : ∀ x ∈ M, x.1 ∈ A ∧ x.2 ∈ B ∧ x.1 + x.2 ∉ Cstar) :
    (M.filter (fun x => x.1 + x.2 = c)).card ≤
      if c ∈ Cstar then 0 else (A.filter (fun a => c - a ∈ B)).card := by sorry

end RecoveryStorage3SUM.Tradeoff
