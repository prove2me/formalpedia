-- Prove2me | Theorems.hex_56.hex_9f.Thm_QCEquivAnd_lemma_3_7
-- name    : QCEquivAnd.lemma_3_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:11:57.056068+00:00
-- url     : https://prove2.me/theorems/569fe365-f57b-5480-a4d5-162ab16f0bbe
-- title:
--   Lemma 3.7 — sparsity $s$ gives a max-degree tree of depth $\Omega(\log s/\log n)$
-- statement:
--   There is an absolute constant $c>0$ such that for every $n\ge2$ and every nonzero real multilinear polynomial $Q$ in $n$ variables of sparsity $s$, $Q$ admits a semi-adaptive max-degree restriction tree of some depth $d$ with
--   $$d\ \ge\ c\cdot\frac{\log_2 s}{\log_2 n}.$$
--
--   This is the structural step of the paper: large sparsity forces a deep tree of full-degree restrictions with a fixed core.
--
--   Differences from the source:
--   - encoding: O(·) / Ω(·) → an explicit constant quantified before n and f (and every other datum); reason: the paper's asymptotic notation is with absolute constants (pp. 3–5, 10, 15–17)
--   - encoding: log → Real.logb 2; reason: any fixed base changes only the absolute constants
--   - encoding: Q nonzero, for every n → Q ≠ 0 as a coefficient vector; n ≥ 2; reason: log n = 0 at n = 1, so the ratio log s / log n is undefined there
--   - reading: deg(Q|ρ) when Q|ρ is the zero polynomial (max of an empty set) → deg(0) = 0 (`MLPoly.deg` is the supremum in ℕ); reason: Example 3.5 (p. 10) states deg(Or_n|ρ) = |ρ⁻¹(∗)| = 0 for the all-zero ρ ∈ D, where Or_n|ρ = 0, so the paper reads the degree of the zero polynomial as 0
-- source:
--   S. K. Bhattacharya, F. Byramji, A. Chattopadhyay, Y. Dahiya, S. Lovett, Quantum–Classical Equivalence for And-Functions, arXiv:2606.03249v1, p. 10, Lemma 3.7

import Mathlib
import Definitions.hex_4a.hex_3d.Def_QCEquivAnd_Restriction

namespace QCEquivAnd

/-- Lemma 3.7 (arXiv:2606.03249v1, p. 10): there is an absolute constant `c > 0` such that every
nonzero real multilinear polynomial `Q` in `n ≥ 2` variables, of sparsity `s`, admits a
semi-adaptive max-degree restriction tree of depth `d ≥ c · log s / log n`. -/
theorem lemma_3_7 :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ Q : MLPoly (Fin n), Q ≠ 0 →
      ∃ (d : ℕ) (D : Finset (Restriction (Fin n))),
        IsSemiAdaptiveTree d D ∧ IsMaxDegTree Q D ∧
        c * (Real.logb 2 (Q.spar : ℝ) / Real.logb 2 (n : ℝ)) ≤ (d : ℝ) := by sorry

end QCEquivAnd
