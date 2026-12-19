-- Prove2me | Theorems.hex_4e.hex_1a.Thm_UniformKIV_zaitsev_prokhorov_poly
-- name    : UniformKIV.zaitsev_prokhorov_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:20:20.537052+00:00
-- url     : https://prove2.me/theorems/4e1aceb7-5c53-50b5-9d03-ff2b4225a6dd
-- title:
--   Zaitsev's Lévy–Prokhorov bound (polynomial form) for normalised bounded sums
-- statement:
--   There is an absolute constant $C>0$ with the following property. Let $m\ge0$, let $\rho$ be a probability law on $\mathbb R^m$ with mean zero such that $\|\xi\|\le a$ almost surely for $\xi\sim\rho$, where $a>0$, and let $\Sigma=E\{\xi\xi^\top\}$ be its covariance. Let $\nu=N(0,\Sigma)$, let $n\ge1$, and let $F_n$ be the law of the normalised sum
--
--   $$S_n=\frac1{\sqrt n}\sum_{i=1}^n\xi_i,\qquad \xi_1,\dots,\xi_n\ \text{i.i.d.}\sim\rho .$$
--
--   Put $\tau=a/\sqrt n$ and
--
--   $$\varepsilon=C\,m^2\,\tau\,\bigl(|\ln\tau|+1\bigr).$$
--
--   Then for every closed set $A\subseteq\mathbb R^m$,
--
--   $$F_n(A)\le\nu(A^{\varepsilon})+\varepsilon ,$$
--
--   where $A^{\varepsilon}=\{x:\operatorname{dist}(x,A)\le\varepsilon\}$. In other words, the Lévy–Prokhorov distance between $F_n$ and $\nu$ is at most $C\,m^2\tau(|\ln\tau|+1)$.
--
--   This is inequality (1.3) of Zaitsev's Theorem 1.1, $\pi(F,\Phi(F))\le c_1k^2\tau(|\ln\tau|+1)$ for $F\in A_k(\tau)$, specialised to $F=F_n$, which belongs to $A_m(c\,a/\sqrt n)$. The bound depends only on $m$ and $\tau$, not on the covariance. Applied to rescaled copies of $S_n$, it yields the exponential bound (1.4), $F_n(A)\le\nu(A^{\lambda})+C'm^2\exp(-c'\lambda/(m^2\tau))$ (Zaitsev, end of §7).
--
--   **Formalization Note.** The Gaussian law $\nu$ is any law satisfying `IsGaussianWithCov` with the covariance $\int x\otimes x\,d\rho$. Closed neighbourhoods are used. They contain the open neighbourhoods in the definition of the Lévy–Prokhorov distance, so the statement is implied by Zaitsev's.
-- source:
--   A. Yu. Zaitsev, Estimates of the Lévy–Prokhorov distance in the multivariate central limit theorem for random variables with finite exponential moments, Teor. Veroyatn. Primen. 31(2) (1986) 246–265 (English transl. Theory Probab. Appl. 31 (1987) 203–220), Theorem 1.1, inequality (1.3), p. 247, with c_1(k) = c_1 k^2; membership of bounded mean-zero laws and of their normalised sums in A_k(c tau) from the discussion of the classes B_k(tau), A_k(tau) on p. 248.

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory UniformKIV

theorem UniformKIV.zaitsev_prokhorov_poly :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (ρ : Measure (EuclideanSpace ℝ (Fin m)))
      [IsProbabilityMeasure ρ] (a : ℝ), 0 < a → (∀ᵐ x ∂ρ, ‖x‖ ≤ a) → ∫ x, x ∂ρ = 0 →
      ∀ ν : Measure (EuclideanSpace ℝ (Fin m)), IsGaussianWithCov ν (∫ x, outer x x ∂ρ) →
      ∀ n : ℕ, 1 ≤ n → ∀ F : Set (EuclideanSpace ℝ (Fin m)), IsClosed F →
        (((Measure.pi (fun _ : Fin n => ρ)).map
            (fun x : Fin n → EuclideanSpace ℝ (Fin m) => (Real.sqrt n)⁻¹ • ∑ i, x i)) F).toReal ≤
          (ν (Metric.cthickening (C * (m : ℝ) ^ 2 * (a / Real.sqrt n) *
              (|Real.log (a / Real.sqrt n)| + 1)) F)).toReal +
            C * (m : ℝ) ^ 2 * (a / Real.sqrt n) * (|Real.log (a / Real.sqrt n)| + 1) := by sorry
