-- Prove2me | Theorems.hex_b0.hex_d8.Thm_CarbonPricingTraffic_section_1_1_rational_piecewise_affine_approximation
-- name    : CarbonPricingTraffic.section_1_1_rational_piecewise_affine_approximation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T02:48:04.557934+00:00
-- url     : https://prove2.me/theorems/b0d81d40-5d9d-5e98-9ce7-198e2941929c
-- title:
--   Approximation by rational, nonnegative, strictly increasing piecewise affine costs (eq. (10))
-- statement:
--   Let $M>0$ and let $f:[0,M]\to\mathbb R$ be continuous and nondecreasing. For every $\varepsilon>0$ there are an integer $n\ge1$, a rational step $h>0$ with $M\le nh$, and a function $g:\mathbb R\to\mathbb R$ such that:
--
--   1. $g$ is continuous and strictly increasing;
--   2. on each piece $[jh,(j+1)h]$, $j<n$, and on the last piece $[nh,\infty)$, $g$ is affine, $g(x)=a\,x+b$, with rational $a>0$ and rational $b$;
--   3. $|f(x)-g(x)|\le\varepsilon$ for all $x\in[0,M]$;
--   4. if $f\ge0$ on $[0,M]$, then $g\ge0$ on $[0,\infty)$.
--
--   In particular, $g$ satisfies every requirement on an edge cost function in eq. (10) of Section 5 at price $\lambda=0$: rational breakpoints $0=\sigma_0<\sigma_1<\dots<\sigma_K<\sigma_{K+1}=\infty$, rational coefficients $a_k>0$ and $b_k$, continuity, strict monotonicity and nonnegativity. This strengthens the remark of Section 1.1 (p. 7) that the class of Section 5 approximates every nondecreasing continuous travel time function on a compact interval: the approximants can be taken with rational input data, to which the exact algorithms of Theorems 5.1–5.3 apply.
-- source:
--   Strengthening of Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.1, p. 7 (approximation remark), to the rational model of Section 5, eq. (10), p. 26

import Mathlib

namespace CarbonPricingTraffic

/-- **Rational piecewise affine approximation** (strengthening of Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.1, p. 7, to the rational
input model of Section 5, eq. (10), p. 26). For every continuous nondecreasing `f` on `[0, M]`
(`M > 0`) and every `ε > 0` there are `n ≥ 1`, a rational step `h > 0` with `M ≤ n h`, and a
continuous strictly increasing `g : ℝ → ℝ` such that on every piece `[j h, (j+1) h]` (`j < n`) and on
the last piece `[n h, ∞)` the function `g` is affine `x ↦ a x + b` with rational `a > 0` and `b`,
`|f(x) - g(x)| ≤ ε` on `[0, M]`, and `g ≥ 0` on `[0, ∞)` whenever `f ≥ 0` on `[0, M]`. -/
theorem section_1_1_rational_piecewise_affine_approximation (M : ℝ) (hM : 0 < M) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc 0 M)) (hmono : MonotoneOn f (Set.Icc 0 M)) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ (n : ℕ) (h : ℚ) (g : ℝ → ℝ), 0 < n ∧ 0 < h ∧ M ≤ n * (h : ℝ) ∧ Continuous g ∧
      StrictMono g ∧
      (∀ j < n, ∃ a b : ℚ, 0 < a ∧
        ∀ x ∈ Set.Icc ((j : ℝ) * h) (((j : ℝ) + 1) * h), g x = (a : ℝ) * x + b) ∧
      (∃ a b : ℚ, 0 < a ∧ ∀ x, (n : ℝ) * h ≤ x → g x = (a : ℝ) * x + b) ∧
      ((∀ x ∈ Set.Icc 0 M, 0 ≤ f x) → ∀ x, 0 ≤ x → 0 ≤ g x) ∧
      ∀ x ∈ Set.Icc 0 M, |f x - g x| ≤ ε := by sorry

end CarbonPricingTraffic
