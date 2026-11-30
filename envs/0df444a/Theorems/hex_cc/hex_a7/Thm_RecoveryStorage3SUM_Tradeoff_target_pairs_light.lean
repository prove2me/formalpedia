-- Prove2me | Theorems.hex_cc.hex_a7.Thm_RecoveryStorage3SUM_Tradeoff_target_pairs_light
-- name    : RecoveryStorage3SUM.Tradeoff.target_pairs_light
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:23:29.161385+00:00
-- url     : https://prove2.me/theorems/cca78099-b9cd-5030-8a5c-e097ce0bd838
-- title:
--   Lemma 4.6: unmarked pairs summing to $c$ number at most $n^\delta\log^2 n$
-- statement:
--   Lemma 4.6, pairs summing to the target, Section 4.2, p.12.
--
--   Let $P$ be a finite set of integer pairs (the pairs of $A\times B$ in the class of $r$), let $C^\star$ be the set of marked values, let $c$ be the target, and let $\theta\in\mathbb N$. Suppose that if $c$ is unmarked then it is light: $\mathrm{count}_P(c)=|\{x\in P:x_1+x_2=c\}|\le\theta$. Then
--
--   $$\bigl|\{x\in P:\ x_1+x_2\notin C^\star,\ x_1+x_2=c\}\bigr|\le\theta.$$
--
--   In the proof of Lemma 4.6 this bounds the part of $M_r$ consisting of pairs summing to $c$ by $n^\delta\log^2 n$. Such pairs contribute nothing when $c$ is marked, and at most $\mathrm{count}(c)<n^\delta\log^2 n$ when $c$ is unmarked, because an unmarked value is light.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.2, Lemma 4.6 and its proof (first part), p.12

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Lemma 4.6 (pairs summing to `c`), p.12: the unmarked pairs of `P` (sum `∉ C⋆`) that sum to
`c` number at most `θ` whenever an unmarked `c` is light (`count(c) ≤ θ`): if `c` is marked they
contribute nothing, otherwise at most `count(c)`. -/
theorem target_pairs_light (P : Finset (ℤ × ℤ)) (Cs : Finset ℤ) (c : ℤ) (θ : ℕ)
    (hlight : c ∉ Cs → (P.filter (fun x => x.1 + x.2 = c)).card ≤ θ) :
    ((P.filter (fun x => x.1 + x.2 ∉ Cs)).filter (fun x => x.1 + x.2 = c)).card ≤ θ := by sorry

end RecoveryStorage3SUM.Tradeoff
