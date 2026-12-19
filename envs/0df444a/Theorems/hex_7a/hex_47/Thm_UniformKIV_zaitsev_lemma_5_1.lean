-- Prove2me | Theorems.hex_7a.hex_47.Thm_UniformKIV_zaitsev_lemma_5_1
-- name    : UniformKIV.zaitsev_lemma_5_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:08:22.821334+00:00
-- url     : https://prove2.me/theorems/7a47d76e-2e19-5fd0-bd76-d45dc7fa1c34
-- title:
--   Lemma 5.1 — non-uniform representation of the smoothed density
-- statement:
--   Let $\nu$ be a probability law on $\mathbb R^k$ with mean $0$ and $\|y\|\le a$ $\nu$-a.s., where $a>0$. Let $\xi_1,\dots,\xi_n$ be i.i.d. with law $\nu$, put $S_n=n^{-1/2}(\xi_1+\dots+\xi_n)$ and $\tau=a/\sqrt n$, and let $W\sim N(0,I_k)$ be independent of $S_n$. Write $\bar S=S_n+\beta W$; its covariance matrix is $D=\mathrm{cov}(\nu)+\beta^2I_k$. Let $\sigma_0>0$ satisfy $\sigma_0^2\|u\|^2\le u^{\mathsf T}Du$ for all $u$.
--
--   There are absolute constants $c_8,c_9,c_{11},c_{12},c_{13}>0$ such that, if $k\ge1$,
--   $$\tau\le\frac{c_8}{k},\qquad\tau\le e^{-1},\qquad \beta^2\ge c_9\,k^3\tau^2|\ln\tau| ,$$
--   then the density $p$ of $\bar S$ has the following representation. Write $Q=x^{\mathsf T}D^{-1}x$. For every $x$ with $\tau\sigma_0^{-1}Q^{1/2}\le c_{11}/k$,
--   $$p(x)=(2\pi)^{-k/2}(\det D)^{-1/2}\exp\Big\{-\tfrac12 Q+\theta\Big(c_{12}\tau+c_{13}\,\frac{\tau}{\sigma_0}\big(k^{3/2}+Q^{3/2}\big)\Big)\Big\},\qquad|\theta|\le1 .$$
--   In other words, both the upper and the lower inequality obtained from $\theta=\pm1$ hold.
--
--   This is a Cramér-type local limit theorem with relative error. Lemma 6.1 applies it, in dimensions $k$ and $k-1$, to conjugate laws, which yields the Gaussian behaviour of conditional densities.
--
--   **Formalization Note** Vectors live in `EuclideanSpace ℝ (Fin k)`. $\mathrm{cov}$, $D(\nu,\beta)=\mathrm{cov}(\nu)+\beta^2I$, $\bar\nu(v)$, the mean vector and $\varphi_D$ are the platform definitions `covMat`, `smoothCov`, `tilt`, `meanVec`, `gaussDens`; `smoothDensity n ν β` is the density of $S_n+\beta W$. The positive number $\sigma_0$ may be any lower bound for the square root of the smallest eigenvalue of $D$.
-- source:
--   A. Yu. Zaitsev, Estimates of the Lévy–Prokhorov distance in the multivariate central limit theorem for random variables with finite exponential moments, Teor. Veroyatn. Primen. 31(2) (1986) 246–265, §5, Lemma 5.1(a), p. 257, eq. (5.1) (proof p. 258, eqs. (5.2)–(5.7)), specialised to summands bounded by a (mean-zero laws on the ball of radius a lie in B_k(a) ⊆ A_k(c a), p. 248), with absolute constants; smoothing b²I and Gaussian part of F merged into β².

import Mathlib
import Definitions.hex_83.hex_10.Def_UniformKIV_conjugateLaw
import Definitions.hex_b8.hex_c6.Def_UniformKIV_smoothDensity

open MeasureTheory UniformKIV

theorem UniformKIV.zaitsev_lemma_5_1 :
    ∃ c8 c9 c11 c12 c13 : ℝ, 0 < c8 ∧ 0 < c9 ∧ 0 < c11 ∧ 0 < c12 ∧ 0 < c13 ∧
      ∀ (k : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν] (a : ℝ),
      1 ≤ k → 0 < a → (∀ᵐ y ∂ν, ‖y‖ ≤ a) → ∫ y, y ∂ν = 0 →
      ∀ n : ℕ, 1 ≤ n → a / Real.sqrt n ≤ c8 / k → a / Real.sqrt n ≤ Real.exp (-1) →
      ∀ β σ0 : ℝ, 0 < σ0 →
      c9 * (k : ℝ) ^ 3 * (a / Real.sqrt n) ^ 2 * |Real.log (a / Real.sqrt n)| ≤ β ^ 2 →
      (∀ u : EuclideanSpace ℝ (Fin k), σ0 ^ 2 * ‖u‖ ^ 2 ≤ quadForm (smoothCov ν β) u u) →
      ∀ x : EuclideanSpace ℝ (Fin k),
        (a / Real.sqrt n) / σ0 * Real.sqrt (quadForm (smoothCov ν β)⁻¹ x x) ≤ c11 / k →
        smoothDensity n ν β x ≤
            Real.exp (-quadForm (smoothCov ν β)⁻¹ x x / 2 +
              (c12 * (a / Real.sqrt n) + c13 * (a / Real.sqrt n) / σ0 *
                ((k : ℝ) * Real.sqrt k + quadForm (smoothCov ν β)⁻¹ x x *
                  Real.sqrt (quadForm (smoothCov ν β)⁻¹ x x)))) /
              Real.sqrt ((2 * Real.pi) ^ k * (smoothCov ν β).det) ∧
          Real.exp (-quadForm (smoothCov ν β)⁻¹ x x / 2 -
              (c12 * (a / Real.sqrt n) + c13 * (a / Real.sqrt n) / σ0 *
                ((k : ℝ) * Real.sqrt k + quadForm (smoothCov ν β)⁻¹ x x *
                  Real.sqrt (quadForm (smoothCov ν β)⁻¹ x x)))) /
              Real.sqrt ((2 * Real.pi) ^ k * (smoothCov ν β).det) ≤
            smoothDensity n ν β x := by sorry
