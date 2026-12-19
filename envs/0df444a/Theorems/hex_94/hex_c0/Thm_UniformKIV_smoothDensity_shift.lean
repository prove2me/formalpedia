-- Prove2me | Theorems.hex_94.hex_c0.Thm_UniformKIV_smoothDensity_shift
-- name    : UniformKIV.smoothDensity_shift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:25:20.873807+00:00
-- url     : https://prove2.me/theorems/94c0e350-e751-509b-b047-bfe46e739136
-- title:
--   Centering identity for the Gaussian-smoothed sum density
-- statement:
--   Let $\nu$ be a probability law on $\mathbb R^k$, $n\ge0$, $\beta\in\mathbb R$, and $\mu\in\mathbb R^k$. Let $p_\nu$ denote the density of $n^{-1/2}(\xi_1+\dots+\xi_n)+\beta W$ for $\xi_i$ i.i.d. with law $\nu$ and an independent $W\sim N(0,I_k)$. Let $\nu_\mu$ be the law of $\xi-\mu$ for $\xi\sim\nu$. Then for every $z\in\mathbb R^k$
--   $$p_\nu(z)=p_{\nu_\mu}\big(z-\sqrt n\,\mu\big).$$
--
--   Centring the summands at $\mu$ shifts the normalised sum by $\sqrt n\,\mu$. This identity lets centred results such as Lemma 5.1 apply to conjugate laws, whose means are not zero.
--
--   **Formalization Note** Vectors live in `EuclideanSpace ℝ (Fin k)`. `smoothDensity n ρ β` is the density of $\bar S=S_n+\beta W$, with $S_n=n^{-1/2}(\xi_1+\dots+\xi_n)$ for $\xi_i$ i.i.d. with law $\rho$ and $W\sim N(0,I_k)$ independent. `tilt ρ v` is the conjugate law $\bar\rho(v)(dy)\propto e^{\langle v,y\rangle}\rho(dy)$.
-- source:
--   A. Yu. Zaitsev, Estimates of the Lévy–Prokhorov distance in the multivariate central limit theorem for random variables with finite exponential moments, Teor. Veroyatn. Primen. 31(2) (1986) 246–265, proof of Lemma 6.1, p. 259 (passage from $\bar S_h$ to the centred conjugate sum, the shift by $a=(0,\dots,0,a_k)$ in (6.3), (6.5)).

import Mathlib
import Definitions.hex_b8.hex_c6.Def_UniformKIV_smoothDensity

open MeasureTheory UniformKIV

theorem UniformKIV.smoothDensity_shift {k : ℕ} (n : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin k)))
    [IsProbabilityMeasure ν] (β : ℝ) (μ z : EuclideanSpace ℝ (Fin k)) :
    smoothDensity n ν β z =
      smoothDensity n (ν.map fun y => y - μ) β (z - Real.sqrt n • μ) := by sorry
