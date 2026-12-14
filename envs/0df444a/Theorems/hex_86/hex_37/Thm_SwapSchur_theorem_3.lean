-- Prove2me | Theorems.hex_86.hex_37.Thm_SwapSchur_theorem_3
-- name    : SwapSchur.theorem_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:12.333327+00:00
-- url     : https://prove2.me/theorems/8637a1e4-199f-5a9b-80db-89a0ec30ca57
-- title:
--   Theorem 3: conditional tails dominated by independent variables give Pr(Σ X_i > T, X_i ≤ R_i) ≤ Pr(Σ Z_i > T)
-- statement:
--   Let $X_1,\dots,X_n$ be nonnegative integer random variables, $R_1,\dots,R_n$ real thresholds, and $Z_1,\dots,Z_n$ mutually independent nonnegative integer random variables, independent of $(X_1,\dots,X_n)$. Suppose that for every $i$, every realization $x_1,\dots,x_{i-1}$ with $x_j\le R_j$ for $j<i$ and every $r\ge0$, $\Pr(X_i>r,\ X_{<i}=x_{<i})\le\Pr(Z_i>r)\Pr(X_{<i}=x_{<i})$, i.e. $\Pr(X_i>r\mid X_{<i}=x_{<i})\le\Pr(Z_i>r)$ (G1). Then for every $T\ge0$, $\Pr(\sum_iX_i>T,\ X_1\le R_1,\dots,X_n\le R_n)\le\Pr(\sum_iZ_i>T)$ (G2).
--
--   Differences from the source:
--   - reading: Pr(X_i > r | X_1 = x_1, …, X_{i−1} = x_{i−1}) ≤ Pr(Z_i > r) (G1) → μ(X_i > r, X_{<i} = x_{<i}) ≤ μ(Z_i > r) · μ(X_{<i} = x_{<i}); reason: multiplied out, so histories of probability zero impose nothing, as the conditional probability is undefined there
--   - encoding: thresholds R_j, T ≥ 0, r ≥ 0 → R_j and T real, r ∈ ℕ; reason: the variables are integer-valued; in the application R(k) = n(k + 1) ln(2n/ϵ) is not an integer
-- source:
--   Brahmachari, Jakab, Pfister, Marvian, arXiv:2610.02103v1, Theorem 3, p. 46

import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace SwapSchur

/-- **Theorem 3** (comparison with independent waiting times), arXiv:2610.02103v1, p. 46.
Let `X_1, …, X_n` be nonnegative integer random variables and `Z_1, …, Z_n` completely independent
nonnegative integer random variables, independent of `(X_1, …, X_n)`. Suppose that for every `i`,
every realization `x_1, …, x_{i−1}` with `x_j ≤ R_j` for all `j < i`, and every `r ≥ 0`,
`Pr(X_i > r | X_1 = x_1, …, X_{i−1} = x_{i−1}) ≤ Pr(Z_i > r)` (G1) (stated multiplied out:
`Pr(X_i > r, X_{<i} = x_{<i}) ≤ Pr(Z_i > r) Pr(X_{<i} = x_{<i})`). Then for every `T ≥ 0`,
`Pr(Σ_i X_i > T, X_1 ≤ R_1, …, X_n ≤ R_n) ≤ Pr(Σ_i Z_i > T)` (G2). -/
theorem theorem_3 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (X Z : Fin n → Ω → ℕ) (hX : ∀ i, Measurable (X i)) (hZ : ∀ i, Measurable (Z i))
    (R : Fin n → ℝ) (hZind : iIndepFun Z μ)
    (hXZ : IndepFun (fun ω i => X i ω) (fun ω i => Z i ω) μ)
    (hG1 : ∀ i : Fin n, ∀ x : Fin n → ℕ, (∀ j, j < i → (x j : ℝ) ≤ R j) → ∀ r : ℕ,
      μ {ω | r < X i ω ∧ ∀ j, j < i → X j ω = x j} ≤
        μ {ω | r < Z i ω} * μ {ω | ∀ j, j < i → X j ω = x j})
    (T : ℝ) (hT : 0 ≤ T) :
    μ {ω | T < ∑ i, (X i ω : ℝ) ∧ ∀ i, (X i ω : ℝ) ≤ R i} ≤
      μ {ω | T < ∑ i, (Z i ω : ℝ)} := by sorry

end SwapSchur
