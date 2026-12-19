-- Prove2me | Theorems.hex_95.hex_3f.Thm_UniformKIV_smoothDensity_marginal
-- name    : UniformKIV.smoothDensity_marginal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:25:45.301664+00:00
-- url     : https://prove2.me/theorems/953fca51-862d-53e8-8f79-fcfa0a6b3526
-- title:
--   Marginal identity for the Gaussian-smoothed sum density
-- statement:
--   Let $\nu$ be a probability law on $\mathbb R^{m+1}$, $n\ge0$ and $\beta\ne0$. Let $p_\nu$ be the density of $\bar S=n^{-1/2}(\xi_1+\dots+\xi_n)+\beta W$ with $\xi_i$ i.i.d. with law $\nu$ and an independent $W\sim N(0,I_{m+1})$. Let $\nu'$ be the law on $\mathbb R^m$ of the first $m$ coordinates of $\xi\sim\nu$. Then for every $w\in\mathbb R^m$
--   $$\int_{\mathbb R}p_\nu(w,s)\,ds=p_{\nu'}(w),$$
--   where $(w,s)\in\mathbb R^{m+1}$ is $w$ with $s$ appended as last coordinate.
--
--   Integrating out the last coordinate of $\bar S$ gives the smoothed sum built from the first $m$ coordinates. This identifies the denominator $p'(x')$ of the conditional density in (6.5).
--
--   **Formalization Note** Vectors live in `EuclideanSpace ℝ (Fin k)`. `smoothDensity n ρ β` is the density of $\bar S=S_n+\beta W$, with $S_n=n^{-1/2}(\xi_1+\dots+\xi_n)$ for $\xi_i$ i.i.d. with law $\rho$ and $W\sim N(0,I_k)$ independent. `tilt ρ v` is the conjugate law $\bar\rho(v)(dy)\propto e^{\langle v,y\rangle}\rho(dy)$.
-- source:
--   A. Yu. Zaitsev, Estimates of the Lévy–Prokhorov distance in the multivariate central limit theorem for random variables with finite exponential moments, Teor. Veroyatn. Primen. 31(2) (1986) 246–265, proof of Lemma 6.1, p. 259, eq. (6.5) ($p'$ is the density of the first $k-1$ coordinates $\bar S'$ of $\bar S$).

import Mathlib
import Definitions.hex_b8.hex_c6.Def_UniformKIV_smoothDensity

open MeasureTheory UniformKIV

theorem UniformKIV.smoothDensity_marginal {m : ℕ} (n : ℕ)
    (ν : Measure (EuclideanSpace ℝ (Fin (m + 1)))) [IsProbabilityMeasure ν] (β : ℝ) (hβ : β ≠ 0)
    (w : EuclideanSpace ℝ (Fin m)) :
    ∫ s, smoothDensity n ν β (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp w) s)) =
      smoothDensity n (ν.map fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))) β w := by sorry
