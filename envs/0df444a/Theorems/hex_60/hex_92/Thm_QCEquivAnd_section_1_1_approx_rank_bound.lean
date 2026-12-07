-- Prove2me | Theorems.hex_60.hex_92.Thm_QCEquivAnd_section_1_1_approx_rank_bound
-- name    : QCEquivAnd.section_1_1_approx_rank_bound
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:10.524663+00:00
-- url     : https://prove2.me/theorems/60927180-5e63-5c82-ae1d-76ea519b2d98
-- title:
--   Section 1.1 display — log-approximate-rank conjecture for And-functions (corrected: additive constant $1+\log$)
-- statement:
--   For every $n$ and every Boolean $f:\{0,1\}^n\to\{0,1\}$, $R^{cc}(f\circ\mathrm{And}_2)\le D^{cc}(f\circ\mathrm{And}_2)$. Moreover there is an absolute constant $C$ such that for every $n\ge2$ and every $f$,
--   $$D^{cc}(f\circ\mathrm{And}_2)\ \le\ C\,(1+\log_2\mathrm{spar}(f))^5\log_2 n\qquad\text{and}\qquad D^{cc}(f\circ\mathrm{And}_2)\ \le\ C\,\bigl(1+\log_2\widetilde{\mathrm{rank}}(f\circ\mathrm{And}_2)\bigr)^{15}(\log_2 n)^6 .$$
--
--   So the log-approximate-rank conjecture holds for And-functions up to poly-logarithmic factors in $n$, although it fails for Xor-functions.
--
--   Differences from the source:
--   - correction: Dcc(f∘And2) = O((log spar(f))^5 · log n) → Dcc ≤ C·(1 + log₂ spar f)^5·log₂ n; reason: for f = And_n, spar(f) = 1, so (log spar)^5 = 0, while f∘And2 is not constant and Dcc ≥ 1; the additive 1 is the usual reading of O(·) for quantities that can be 0
--   - correction: Dcc(f∘And2) = O((log rank~(f∘And2))^15 · (log n)^6) → Dcc ≤ C·(1 + log₂ rank~(f∘And2))^15·(log₂ n)^6; reason: for f = And_n, M_F has a single 1-entry, so rank~(F) = 1 and log rank~ = 0, while Dcc ≥ 1
--   - reading: for every n (asymptotic bound with a (log n)-factor) → for every n ≥ 2; reason: at n = 1, log n = 0 makes the right side 0, while f = x₁ gives Dcc(f∘And2) ≥ 1; the asymptotic notation concerns n ≥ 2
--   - encoding: O(·) / Ω(·) → an explicit constant quantified before n and f (and every other datum); reason: the paper's asymptotic notation is with absolute constants (pp. 3–5, 10, 15–17)
--   - encoding: log → Real.logb 2; reason: any fixed base changes only the absolute constants
--   - encoding: Rcc: public-coin randomized protocols with error ≤ 1/3 → PermInvCC.Rpub: a finite law on public coins and a protocol tree per coin value, leaf label as output; reason: on finite input sets finitely many coin values suffice; the output convention changes the cost by at most one bit, absorbed in the constants
-- source:
--   S. K. Bhattacharya, F. Byramji, A. Chattopadhyay, Y. Dahiya, S. Lovett, Quantum–Classical Equivalence for And-Functions, arXiv:2606.03249v1, p. 5, Section 1.1, display

import Mathlib
import Definitions.hex_7c.hex_7f.Def_QCEquivAnd_Gamma2

namespace QCEquivAnd

/-- Section 1.1, display on p. 5 (arXiv:2606.03249v1):
`Rcc(f ∘ And2) ≤ Dcc(f ∘ And2) = O((log spar(f))^5 · log n) = O((log rank~(f ∘ And2))^15 · (log n)^6)`,
i.e. the log-approximate-rank conjecture holds for And-functions up to poly-log factors.
Stated with absolute constants for every `n ≥ 2`; the `1 +` inside both bounds repairs the printed
`(log spar)^5` and `(log rank~)^15`, which vanish for `f = And_n` while `Dcc(f ∘ And2) ≥ 1`. -/
theorem section_1_1_approx_rank_bound :
    (∀ (n : ℕ) (f : Cube (Fin n) → Bool), Rcc (andFun f) ≤ Dcc (andFun f)) ∧
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ f : Cube (Fin n) → Bool,
      (Dcc (andFun f) : ℝ) ≤ C * (1 + Real.logb 2 (spar f : ℝ)) ^ 5 * Real.logb 2 (n : ℝ) ∧
      (Dcc (andFun f) : ℝ) ≤
        C * (1 + Real.logb 2 (approxRank (andFun f) : ℝ)) ^ 15 * Real.logb 2 (n : ℝ) ^ 6 := by sorry

end QCEquivAnd
