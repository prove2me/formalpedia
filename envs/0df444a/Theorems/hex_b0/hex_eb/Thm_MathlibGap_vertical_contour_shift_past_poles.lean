-- Prove2me | Theorems.hex_b0.hex_eb.Thm_MathlibGap_vertical_contour_shift_past_poles
-- name    : MathlibGap.vertical_contour_shift_past_poles
-- status  : Proved
-- author  : @domodus
-- created : 2026-11-27T18:35:35.2808+00:00
-- url     : https://prove2.me/theorems/b0eba8e3-2d74-4ecf-99ea-d041de6e3c9b
-- title:
--   Shifting a vertical line of integration past finitely many poles
-- statement:
--   This is the contour shift used throughout analytic number theory, in three parts.
--
--   (a) Let $c_2<c_1$ and let $S\subset\mathbb C$ be a finite set of points with $c_2<\operatorname{Re}s_0<c_1$. Let $F$ be holomorphic on an open neighbourhood of the closed strip $c_2\le\operatorname{Re}s\le c_1$ minus $S$, and meromorphic at each point of $S$ (poles of finite order). Suppose there are $Y_0>|\operatorname{Im}s_0|$ for all $s_0\in S$ and an integrable $\phi:\mathbb R\to\mathbb R$ tending to $0$ at $\pm\infty$ with
--   $$|F(\sigma+iy)|\le\phi(y)\qquad(c_2\le\sigma\le c_1,\ |y|\ge Y_0).$$
--   For each $s_0\in S$ let $r(s_0)>0$ be a radius whose closed disc lies inside the open strip and contains no other point of $S$. Then
--   $$\frac1{2\pi}\int_{\mathbb R}F(c_1+iy)\,dy-\frac1{2\pi}\int_{\mathbb R}F(c_2+iy)\,dy=\sum_{s_0\in S}\frac1{2\pi i}\oint_{|z-s_0|=r(s_0)}F(z)\,dz.$$
--
--   (b) For any $F$, $r\ge0$ and $M$ with $|F|\le M$ on the circle $|z-s_0|=r$,
--   $$\Big|\frac1{2\pi i}\oint_{|z-s_0|=r}F(z)\,dz\Big|\le rM.$$
--
--   (c) If $B$ is holomorphic on the closed disc $|z-s_0|\le r$ with $r>0$, then for every $k\ge0$
--   $$\frac1{2\pi i}\oint_{|z-s_0|=r}\frac{B(z)}{(z-s_0)^{k+1}}\,dz=\frac{B^{(k)}(s_0)}{k!}.$$
--
--   Circle integrals are Mathlib's `circleIntegral`, and "meromorphic of finite order" is `MeromorphicAt`, which also allows removable singularities.
-- source:
--   Residue theorem and Cauchy's integral formula for derivatives, e.g. E. C. Titchmarsh, The Theory of Functions, 2nd ed., Oxford 1939, Chapter 3. Formalized for Prove2Me, Lindelöf hypothesis mission, milestone 17 (fourth moment of zeta).

import Mathlib

open Complex

namespace MathlibGap

theorem vertical_contour_shift_past_poles :
    (∀ (c₁ c₂ : ℝ) (S : Finset ℂ) (F : ℂ → ℂ) (φ : ℝ → ℝ) (Y₀ : ℝ) (r : ℂ → ℝ),
      c₂ < c₁ →
      (∀ s₀ ∈ S, c₂ < s₀.re ∧ s₀.re < c₁) →
      (∃ V : Set ℂ, IsOpen V ∧ {s : ℂ | c₂ ≤ s.re ∧ s.re ≤ c₁} ⊆ V ∧
        DifferentiableOn ℂ F (V \ (S : Set ℂ))) →
      (∀ s₀ ∈ S, MeromorphicAt F s₀) →
      MeasureTheory.Integrable φ →
      Filter.Tendsto φ (Filter.cocompact ℝ) (nhds 0) →
      (∀ s₀ ∈ S, |s₀.im| < Y₀) →
      (∀ σ ∈ Set.Icc c₂ c₁, ∀ y : ℝ, Y₀ ≤ |y| → ‖F (σ + y * I)‖ ≤ φ y) →
      (∀ s₀ ∈ S, 0 < r s₀ ∧
        Metric.closedBall s₀ (r s₀) ⊆ {s : ℂ | c₂ < s.re ∧ s.re < c₁} ∧
        ∀ s₁ ∈ S, s₁ ≠ s₀ → s₁ ∉ Metric.closedBall s₀ (r s₀)) →
      1 / (2 * Real.pi) * (∫ y : ℝ, F (c₁ + y * I)) -
          1 / (2 * Real.pi) * (∫ y : ℝ, F (c₂ + y * I)) =
        ∑ s₀ ∈ S, (2 * Real.pi * I)⁻¹ * ∮ z in C(s₀, r s₀), F z) ∧
    (∀ (F : ℂ → ℂ) (s₀ : ℂ) (r M : ℝ), 0 ≤ r → (∀ z ∈ Metric.sphere s₀ r, ‖F z‖ ≤ M) →
      ‖(2 * Real.pi * I)⁻¹ * ∮ z in C(s₀, r), F z‖ ≤ r * M) ∧
    (∀ (B : ℂ → ℂ) (s₀ : ℂ) (r : ℝ) (k : ℕ), 0 < r →
      DifferentiableOn ℂ B (Metric.closedBall s₀ r) →
      (2 * Real.pi * I)⁻¹ * (∮ z in C(s₀, r), B z / (z - s₀) ^ (k + 1)) =
        iteratedDeriv k B s₀ / k.factorial) := by sorry

end MathlibGap
