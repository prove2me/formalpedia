-- Prove2me | Theorems.hex_9f.hex_c7.Thm_HOTrap_lemma_A_3_line
-- name    : HOTrap.lemma_A_3_line
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:31:08.158969+00:00
-- url     : https://prove2.me/theorems/9fc7acb7-1d66-5c22-96e7-4ce69a41f12f
-- title:
--   Lemma A.3 (one-dimensional case) — Hölder Taylor remainder on a line
-- statement:
--   This is the one-dimensional, zeroth-derivative case of the Hölder Taylor remainder estimate (Lemma A.3, Eq. (54)).
--
--   Let $m\ge 0$, $0<\beta\le 1$ and $M\ge 0$. Let $h:\mathbb R\to\mathbb R$ be $m$ times continuously differentiable, and let $a,t\in\mathbb R$. Assume the $m$-th derivative is $\beta$-Hölder at the base point $a$ along the segment between $a$ and $t$:
--
--   $$|h^{(m)}(x)-h^{(m)}(a)|\le M\,|x-a|^{\beta}\qquad\text{for all } x \text{ between } a \text{ and } t.$$
--
--   Then the degree-$m$ Taylor polynomial of $h$ at $a$ approximates $h(t)$ with error
--
--   $$\Bigl|h(t)-\sum_{k=0}^{m}\frac{h^{(k)}(a)}{k!}(t-a)^k\Bigr|\le \frac{M}{m!}\,|t-a|^{m+\beta}.$$
--
--   This is the scalar estimate behind the interpolation error bounds used for line integration and separator models in the trapping algorithm: applied along a segment, it controls how far $f$ restricted to the segment is from a polynomial of degree $m$.
--
--   **Formalization Note** The constant $1/m!$ is a valid choice of $a_{m,\beta}$ in Lemma A.3 (the paper's sharper constant $1/\prod_{i=1}^{m}(i+\beta)$ is not needed for the mission). The hypothesis $\beta\le 1$ is kept to match the paper's setting.
-- source:
--   Zhou–Sugiyama–Suzuki, Finding Stationary Points under Higher-Order Smoothness: Trapping Algorithms and First-Order Lower Bounds, arXiv:2610.02791, Appendix A, Lemma A.3, Eq. (54), p.54 (case d = 1, j = 0, with constant 1/m!)

import Mathlib

namespace HOTrap
theorem lemma_A_3_line (m : ℕ) (β M : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hM : 0 ≤ M) (h : ℝ → ℝ)
    (hh : ContDiff ℝ m h) (a t : ℝ)
    (hH : ∀ x ∈ Set.uIcc a t, |iteratedDeriv m h x - iteratedDeriv m h a| ≤ M * |x - a| ^ β) :
    |h t - ∑ k ∈ Finset.range (m + 1), iteratedDeriv k h a * (t - a) ^ k / (k.factorial : ℝ)| ≤
      M * |t - a| ^ ((m : ℝ) + β) / (m.factorial : ℝ) := by sorry
end HOTrap
