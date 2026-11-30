-- Prove2me | Theorems.hex_5a.hex_c2.Thm_RecoveryStorage3SUM_Tradeoff_finite_markov
-- name    : RecoveryStorage3SUM.Tradeoff.finite_markov
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:24:33.247758+00:00
-- url     : https://prove2.me/theorems/5ac2a5f7-2e1f-5fe5-9694-2d10d2011abd
-- title:
--   Markov on a finite uniform space: $t\,|\{X\ge t\}|\le\sum X$
-- statement:
--   Markov's inequality on a finite uniform space, as used after Lemma 4.3 (p.11) and in Lemma 4.6 (p.12).
--
--   Let $\Omega$ be a finite set, $X:\Omega\to\mathbb R$ with $X\ge0$ on $\Omega$, and $t\in\mathbb R$. Then
--
--   $$t\cdot\bigl|\{\omega\in\Omega:\ X(\omega)\ge t\}\bigr|\le\sum_{\omega\in\Omega}X(\omega).$$
--
--   For $t>0$ and $\omega$ uniform on $\Omega$, this is $\Pr[X\ge t]\le\mathbb E[X]/t$. In the paper, $\Omega$ is the set of choices of a run's prime and partition, and $X=\sum_{i,r}d_{i,r}^2$. Lemma 4.3 gives $\mathbb E[X]\le2n^2$, so a partition fails the load check $X\le2n^2\log^2 n$ with probability at most $1/\log^2 n$. The same inequality turns the expectation bound of Lemma 4.6 into its tail bound.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1 ('By Lemma 4.3 and Markov's inequality, a fixed partition fails the load check with probability at most 1/log^2 n'), p.11; proof of Lemma 4.6 ('by Markov's inequality'), p.12

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Markov's inequality over a finite uniform sample space, as used in Lemma 4.3 (load check) and
Lemma 4.6, pp.11–12: for a nonnegative `X` on a finite set `Ω` of equally likely outcomes (e.g.
pairs of a prime and a partition), `t · |{ω : X ω ≥ t}| ≤ ∑_ω X ω`, i.e.
`Pr[X ≥ t] ≤ E[X] / t`. -/
theorem finite_markov {α : Type} (Ω : Finset α) (X : α → ℝ) (hX : ∀ ω ∈ Ω, 0 ≤ X ω) (t : ℝ) :
    t * ((Ω.filter (fun ω => t ≤ X ω)).card : ℝ) ≤ ∑ ω ∈ Ω, X ω := by sorry

end RecoveryStorage3SUM.Tradeoff
