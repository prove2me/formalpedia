-- Prove2me | Theorems.hex_7a.hex_1a.Thm_RecGaussColoring_Main_T15_threshold_correct
-- name    : RecGaussColoring.Main.T15.threshold_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:08:19.989385+00:00
-- url     : https://prove2.me/theorems/7a1af88c-97b5-564b-b21e-fbcbbfad36ed
-- title:
--   The certified bisection threshold approximates the exact KMS threshold
-- statement:
--   Let $c > 0$ be rational. There is $n_0$ such that for every $n \ge n_0$ there is a real $t > 0$ with
--   $$\bar\Phi(t) = n^{-1/(5+3c)} \qquad\text{and}\qquad |\tilde t_n - t| \le \frac1{n^3},$$
--   where $\tilde t_n = \mathtt{thresh}\,c\,n$ is the rational threshold computed by the certified bisection of `RecGaussColoring_T15_Alg`, and $\bar\Phi = 1 - \Phi$ is the standard Gaussian tail.
--
--   The algorithm cannot compute the irrational threshold of the analysis. This lemma bounds the error of its rational substitute.
--
--   **Formalization Note.** The bisection runs on $[0, \mathrm{size}(n)+2]$ for $9\,\mathrm{size}(n) + 10$ steps. It compares $n^{q}\,\tilde\Phi(x)^{5q+3p} \ge 1$ for $c = p/q$, where $\tilde\Phi(x) = (1 - S_L(x)/S_L(T))/2$ and $S_L$ is the truncated Taylor series of $\int_0^x e^{-u^2/2}du$.
-- source:
--   Narang–Tang, Improved SDP Coloring of 3-Colorable Graphs (STOC 2027 submission #295), Theorem 1.5 (p. 5) and its proof in §3.2 (p. 21); Gaussian sampler: STOC2027BoolCSP Lemma 7.3. Threshold of the rounding step: Φ̄(t) = n^{-1/(5+3c)}.

import Definitions.hex_26.hex_7e.Def_RecGaussColoring_T15_Alg
import Definitions.hex_fc.hex_09.Def_RecGaussColoring_Main_Rounding

open scoped RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology
noncomputable section

namespace RecGaussColoring.Main.T15

/-- The certified bisection threshold `t̃ = thresh c n` (rational `c > 0`) is within `1/n³` of the
exact threshold `t > 0` defined by `Φ̄(t) = n^{-1/(5+3c)}`, for all large `n`. -/
theorem threshold_correct (c : ℚ) (hc : 0 < c) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ t : ℝ, 0 < t ∧
      PhiTail t = (n : ℝ)^(-1/(5+3*(c:ℝ))) ∧
      |((thresh c n : ℚ) : ℝ) - t| ≤ 1 / (n : ℝ)^3 := by sorry

end RecGaussColoring.Main.T15
