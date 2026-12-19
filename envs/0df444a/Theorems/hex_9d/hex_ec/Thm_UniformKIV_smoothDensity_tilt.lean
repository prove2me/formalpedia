-- Prove2me | Theorems.hex_9d.hex_ec.Thm_UniformKIV_smoothDensity_tilt
-- name    : UniformKIV.smoothDensity_tilt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:25:02.309687+00:00
-- url     : https://prove2.me/theorems/9dec2bed-cc12-55e9-944a-d0121ff13c6e
-- title:
--   Conjugate-density identity (4.1) for the Gaussian-smoothed sum
-- statement:
--   Let $\rho$ be a probability law on $\mathbb R^k$ supported (almost surely) in a ball $\{\|y\|\le a\}$, let $n\ge1$ and $\beta\neq0$. Let $p$ be the density of $\bar S=S_n+\beta W$, where $S_n=n^{-1/2}(\xi_1+\dots+\xi_n)$ with $\xi_i$ i.i.d. with law $\rho$, and $W\sim N(0,I_k)$ is independent of them. For $h\in\mathbb R^k$ put $v=h/\sqrt n$ and $M(v)=\int e^{\langle v,y\rangle}\rho(dy)$, and let $p_h$ be the density of the smoothed sum built in the same way from the conjugate law $\bar\rho(v)(dy)=M(v)^{-1}e^{\langle v,y\rangle}\rho(dy)$. Then for every $z\in\mathbb R^k$
--   $$p(z)=M(v)^n\,\exp\Big\{\frac{\beta^2\|h\|^2}{2}-\langle h,z\rangle\Big\}\;p_h\big(z-\beta^2h\big).$$
--
--   Equivalently, $e^{\langle z,h\rangle}p(z)/\mathbf E e^{\langle\bar S,h\rangle}$ is the density of the conjugate law of $\bar S$ with parameter $h$, since $\mathbf Ee^{\langle\bar S,h\rangle}=M(v)^ne^{\beta^2\|h\|^2/2}$ and the conjugate of $\beta W$ is $N(\beta^2h,\beta^2I_k)$. This is Zaitsev's relation (4.1). It transfers estimates at the mean of a conjugate law to estimates of $p$ at an arbitrary point, as in (6.5).
--
--   **Formalization Note** Vectors live in `EuclideanSpace ℝ (Fin k)`. `smoothDensity n ρ β` is the density of $\bar S=S_n+\beta W$, with $S_n=n^{-1/2}(\xi_1+\dots+\xi_n)$ for $\xi_i$ i.i.d. with law $\rho$ and $W\sim N(0,I_k)$ independent. `tilt ρ v` is the conjugate law $\bar\rho(v)(dy)\propto e^{\langle v,y\rangle}\rho(dy)$.
-- source:
--   A. Yu. Zaitsev, Estimates of the Lévy–Prokhorov distance in the multivariate central limit theorem for random variables with finite exponential moments, Teor. Veroyatn. Primen. 31(2) (1986) 246–265, §4, p. 254, eq. (4.1) (density of the conjugate law of $\bar S$), used in the proof of Lemma 6.1, p. 259, eq. (6.5).

import Mathlib
import Definitions.hex_83.hex_10.Def_UniformKIV_conjugateLaw
import Definitions.hex_b8.hex_c6.Def_UniformKIV_smoothDensity

open MeasureTheory UniformKIV

theorem UniformKIV.smoothDensity_tilt {k : ℕ} (n : ℕ) (ρ : Measure (EuclideanSpace ℝ (Fin k)))
    [IsProbabilityMeasure ρ] (a : ℝ) (hb : ∀ᵐ y ∂ρ, ‖y‖ ≤ a) (β : ℝ) (hβ : β ≠ 0)
    (h z : EuclideanSpace ℝ (Fin k)) :
    smoothDensity n ρ β z =
      (∫ y, Real.exp (inner ℝ ((Real.sqrt n)⁻¹ • h) y) ∂ρ) ^ n *
        Real.exp (β ^ 2 * ‖h‖ ^ 2 / 2 - inner ℝ h z) *
        smoothDensity n (tilt ρ ((Real.sqrt n)⁻¹ • h)) β (z - β ^ 2 • h) := by sorry
