-- Prove2me | Theorems.hex_c2.hex_90.Thm_RecoveryStorage3SUM_Tradeoff_class_size_comb
-- name    : RecoveryStorage3SUM.Tradeoff.class_size_comb
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:20:32.43142+00:00
-- url     : https://prove2.me/theorems/c29089ca-8f7e-45b1-873c-591a87fbabeb
-- title:
--   Lemma 4.6: combining both parts, $|M_r|\le 2T$
-- statement:
--   Conclusion of the proof of Lemma 4.6 (class size bound), p.12.
--
--   Let $A,B\subseteq\mathbb Z$ be finite, let $C^\star$ be the marked set, and let $M=M_r$ be a set of unmarked pairs: each $(a,b)\in M$ has $a\in A$, $b\in B$ and $a+b\notin C^\star$. Fix a target $c$ and a threshold $T$. Suppose that
--
--   1. if $c$ is unmarked then it is light: $\mathrm{count}(c)=|\{a\in A:c-a\in B\}|\le T$;
--   2. the pairs of $M$ whose sum is not $c$ number at most $T$.
--
--   Then
--
--   $$|M|\le2T.$$
--
--   With $T=n^{\delta}\log^2 n$ this is the bound $|M_r|\le2n^{\delta}\log^2 n$ of Lemma 4.6. Item 2 holds with probability $1-O(1/\log n)$ by the expectation and Markov estimates.
--
--   **Formalization Note** The threshold $T$ is a natural number.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.2, proof of Lemma 4.6 (combining both parts), p.12

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Lemma 4.6, p.12 (combining both parts): if the target `c`, when unmarked, is light
(`count(c) ≤ T`), and the pairs of `M_r` with sum `≠ c` number at most `T`, then `|M_r| ≤ 2T`
(with `T = n^δ log² n` this is `|M_r| ≤ 2 n^δ log² n`). -/
theorem class_size_comb (A B Cstar : Finset ℤ) (M : Finset (ℤ × ℤ)) (c : ℤ) (T : ℕ)
    (hM : ∀ x ∈ M, x.1 ∈ A ∧ x.2 ∈ B ∧ x.1 + x.2 ∉ Cstar)
    (hlight : c ∉ Cstar → (A.filter (fun a => c - a ∈ B)).card ≤ T)
    (hY : (M.filter (fun x => ¬ x.1 + x.2 = c)).card ≤ T) :
    M.card ≤ 2 * T := by sorry

end RecoveryStorage3SUM.Tradeoff
