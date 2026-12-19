-- Prove2me | Theorems.hex_81.hex_c7.Thm_UniformKIV_zaitsev_coupling_fixed
-- name    : UniformKIV.zaitsev_coupling_fixed
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:44:42.243759+00:00
-- url     : https://prove2.me/theorems/81c77e50-e4d4-52ee-9775-33b60eac534b
-- title:
--   Zaitsev's finite-dimensional coupling at a fixed deviation level
-- statement:
--   There are absolute constants $C,c>0$ with the following property. Let $m\ge0$, let $\rho$ be a probability law on $\mathbb R^m$ with mean zero whose Euclidean norm is bounded, $\|\xi\|\le a$ almost surely for $\xi\sim\rho$, let $n\ge1$ and let $\delta>0$. Then there is a probability space carrying i.i.d. vectors $\xi_1,\dots,\xi_n\sim\rho$ and a centred Gaussian vector $\zeta\in\mathbb R^m$ with the same covariance as $\xi_1$,
--
--   $$\operatorname{Cov}(\zeta)=E\{\xi_1\xi_1^\top\},$$
--
--   such that
--
--   $$P\Big(\Big\|\frac1{\sqrt n}\sum_{i=1}^n\xi_i-\zeta\Big\|_{\mathbb R^m}>\delta\Big)\le C\,m^2\exp\Big(-\frac{c\,\delta\sqrt n}{m^2a}\Big).$$
--
--   This is Zaitsev's strong approximation theorem in the form used by Singh and Vijaykumar (Lemma B.2). Zaitsev's Theorem 1.1 bounds the Lévy–Prokhorov-type quantity $\pi(F,\Phi;\lambda)\le c\,d^2\exp\{-\lambda/(c\,d^2\tau)\}$ for laws $F$ of the class $A_d(\tau)$, which contains the normalised sum with $\tau$ of order $a/\sqrt n$; the Strassen–Dudley theorem turns this into a coupling for each fixed level $\lambda=\delta$. It is the finite-dimensional engine of the bounded Hilbert-space coupling (Proposition B.7), which is applied after projecting onto an $m$-dimensional subspace.
--
--   **Formalization Note.** The coupling is a probability measure $\pi$ on $(\mathbb R^m)^n\times\mathbb R^m$ whose first marginal is the product law $\rho^{\otimes n}$ and whose second marginal is Gaussian with covariance $E\{\xi\otimes\xi^*\}$. The coupling may depend on $\delta$, as in the Strassen–Dudley step of Zaitsev's result; this replaces the earlier child `UniformKIV.zaitsev_coupling`, in which one coupling served every $\delta$ — a stronger statement that Zaitsev (arXiv:2511.02033) describes as not available for $d>1$. For $m=0$ the space is trivial and the bound reads $0$.
-- source:
--   Singh and Vijaykumar, Kernel ridge regression inference, arXiv:2302.06578v1, Lemma B.2 (p. 25), citing A. Yu. Zaitsev, Estimates of the Levy-Prokhorov distance in the multivariate central limit theorem for random variables with finite exponential moments, Theory Probab. Appl. 31(2) (1986) 203-220, Theorem 1.1; the coupling form for a fixed level is eqs. (17)-(18) of A. Yu. Zaitsev, Estimates of transport distance in the central limit theorem, arXiv:2511.02033 (Prokhorov bound plus the Strassen-Dudley theorem).

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory UniformKIV

theorem UniformKIV.zaitsev_coupling_fixed :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (m : ℕ) (ρ : Measure (EuclideanSpace ℝ (Fin m)))
      [IsProbabilityMeasure ρ] (a : ℝ), (∀ᵐ x ∂ρ, ‖x‖ ≤ a) → ∫ x, x ∂ρ = 0 →
      ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 < δ →
      ∃ π : Measure ((Fin n → EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m)),
        IsProbabilityMeasure π ∧
        π.map Prod.fst = Measure.pi (fun _ : Fin n => ρ) ∧
        IsGaussianWithCov (π.map Prod.snd) (∫ x, outer x x ∂ρ) ∧
        (π {p | δ < ‖(Real.sqrt n)⁻¹ • ∑ i, p.1 i - p.2‖}).toReal ≤
          C * (m : ℝ) ^ 2 * Real.exp (-(c * δ * Real.sqrt n / ((m : ℝ) ^ 2 * a))) := by sorry
