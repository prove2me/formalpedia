-- Prove2me | Theorems.hex_9e.hex_aa.Thm_UniformKIV_bounded_hilbert_coupling
-- name    : UniformKIV.bounded_hilbert_coupling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:33:25.430484+00:00
-- url     : https://prove2.me/theorems/9eaa53ef-7a79-5927-9061-97abaa27a306
-- title:
--   Gaussian coupling for bounded sums in a separable Hilbert space
-- statement:
--   There is a universal constant $C>0$ with the following property. Let $H$ be a separable real Hilbert space and $\rho$ a Borel probability measure on $H$ with mean zero, concentrated on the ball $\{\|x\|\le a\}$, and with covariance operator $\Sigma=\int x\otimes x^*\,d\rho(x)$. Let $n,m\ge1$ be integers and $0<\eta\le 1/2$. Then there is a probability space carrying i.i.d. $U_1,\dots,U_n\sim\rho$ and a centred Gaussian element $Z\in H$ with covariance $\Sigma$ such that
--
--   $$P\Big(\Big\|\frac1{\sqrt n}\sum_{i=1}^nU_i-Z\Big\|>C\Big\{\sqrt{\log(6/\eta)}\,\sigma(\Sigma,m)+\frac{a\,m^2\log(m^2/\eta)}{\sqrt n}\Big\}\Big)\le\eta ,$$
--
--   where $\sigma(\Sigma,m)=(\sum_{s>m}\nu_s(\Sigma))^{1/2}$ is the local width.
--
--   This is the bounded-data coupling of Singh and Vijaykumar (Kernel ridge regression inference, arXiv:2302.06578v1, Proposition B.7), stated for $Z=n^{-1/2}\sum_iZ_i$. Its proof projects onto the top-$m$ eigenvectors of $\Sigma$, couples the projected sums by Zaitsev's (1987) multivariate coupling, and controls the two tails by Bernstein's inequality in Hilbert space and Gaussian concentration. It is the coupling input to Theorem G.1 of the mission paper.
--
--   **Formalization Note.** The coupling is a probability measure on $H^n\times H$ whose first marginal is the product law $\rho^{\otimes n}$ and whose second marginal is Gaussian with covariance $\Sigma$. The restriction $\eta\le1/2$ keeps $\log(m^2/\eta)$ bounded away from $0$, so the constant can absorb $\log C'$ and the lower-order term $a\log(2/\eta)/\sqrt n$, as in the proof of Proposition B.7.
-- source:
--   Singh and Vijaykumar, Kernel ridge regression inference, arXiv:2302.06578v1, https://arxiv.org/abs/2302.06578v1, Proposition B.7 (pp. 28-29), using Lemma B.2 (Zaitsev 1987, Theorem 1.1), Lemma B.4 and Lemma B.6; cited as Theorem A.1 of Singh and Vijaykumar (2023) in the proof of Theorem G.1 of Lob, Singh and Vijaykumar, arXiv:2511.21603v3 (p. 93).

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory UniformKIV

universe u

theorem UniformKIV.bounded_hilbert_coupling :
    ∃ C : ℝ, 0 < C ∧ ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
      (ρ : Measure H) [IsProbabilityMeasure ρ] (a : ℝ), (∀ᵐ x ∂ρ, ‖x‖ ≤ a) → ∫ x, x ∂ρ = 0 →
      ∀ (n m : ℕ), 1 ≤ n → 1 ≤ m → ∀ η : ℝ, 0 < η → η ≤ 1 / 2 →
      ∃ π : Measure ((Fin n → H) × H), IsProbabilityMeasure π ∧
        π.map Prod.fst = Measure.pi (fun _ : Fin n => ρ) ∧
        IsGaussianWithCov (π.map Prod.snd) (∫ x, outer x x ∂ρ) ∧
        (π {p | C * (Real.sqrt (Real.log (6 / η)) * localWidth (∫ x, outer x x ∂ρ) m +
            a * (m : ℝ) ^ 2 * Real.log ((m : ℝ) ^ 2 / η) / Real.sqrt n) <
          ‖(Real.sqrt n)⁻¹ • ∑ i, p.1 i - p.2‖}).toReal ≤ η := by sorry
