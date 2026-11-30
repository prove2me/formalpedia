-- Prove2me | Theorems.hex_63.hex_f9.Thm_RecoveryStorage3SUM_Tradeoff_attempt_cap
-- name    : RecoveryStorage3SUM.Tradeoff.attempt_cap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:25:31.009116+00:00
-- url     : https://prove2.me/theorems/63f9e51d-7a13-5d93-881c-5e11c0f62682
-- title:
--   Capped retry loop: $(C/\log n)^A\le n^{-d}$ for $A\ge\log n\ge Ce^d$
-- statement:
--   Capped retry loop, Section 3 (p.6) and the paragraph after Lemma 4.3 (p.11).
--
--   Each preprocessing attempt fails the load check with probability at most $C/\log n$ (Markov's inequality and a union bound over the $K$ partitions). The loop is capped at $\log n$ attempts, and independent attempts all fail with probability at most $(C/\log n)^A$. Let $n>1$, $C\ge0$, $d\ge0$, and let $A$ be a natural number. If
--
--   $$\log n\ge C e^{d}\qquad\text{and}\qquad A\ge\log n,$$
--
--   then
--
--   $$\Bigl(\frac{C}{\log n}\Bigr)^{A}\le n^{-d}.$$
--
--   Hence, for every fixed $d$ and all sufficiently large $n$, the capped loop succeeds except with probability $n^{-d}$, i.e. with high probability.
--
--   **Formalization Note** $\log$ is the natural logarithm and $n^{-d}$ is the real power.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 3 (loop capped at log n attempts), p.6; Section 4.1, paragraph after Lemma 4.3, p.11

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 3 and the paragraph after Lemma 4.3, pp.6, 11: each preprocessing attempt fails with
probability at most `C / log n`, and the loop is capped at `A ≥ log n` attempts. Once
`log n ≥ C e^d`, all attempts fail with probability at most `(C / log n)^A ≤ n^{-d}`. -/
theorem attempt_cap (n C d : ℝ) (A : ℕ) (hn : 1 < n) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hlog : C * Real.exp d ≤ Real.log n) (hA : Real.log n ≤ A) :
    (C / Real.log n) ^ A ≤ n ^ (-d) := by sorry

end RecoveryStorage3SUM.Tradeoff
