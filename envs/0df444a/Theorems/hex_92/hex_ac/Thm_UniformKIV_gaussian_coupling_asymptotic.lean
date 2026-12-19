-- Prove2me | Theorems.hex_92.hex_ac.Thm_UniformKIV_gaussian_coupling_asymptotic
-- name    : UniformKIV.gaussian_coupling_asymptotic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:52:27.600465+00:00
-- url     : https://prove2.me/theorems/92acdede-fc1b-5522-8670-947d723562b9
-- title:
--   Gaussian coupling of $\sqrt n(\hat h-h_{\mu,\lambda})$ at polynomial relative accuracy
-- statement:
--   Assume the hypotheses of Theorem 1 as corrected in this mission (including the noise floor, $\mu_n^\beta r<\lambda_n^{1/2}$ eventually, and the well-specified first stage). Let $\Sigma_n=E(U\otimes U^*)$ be the covariance of the influence summand at $(\mu_n,\lambda_n)$, and $\tilde m_n=\tilde m(\lambda_n,\mu_n)$.
--
--   Then there are constants $a,K>0$ such that for all sufficiently large $n$ there is a coupling of an i.i.d. sample $D$ of size $n$ with a centred Gaussian element $Z\in H_x$ of covariance $\Sigma_n$ satisfying
--
--   $$P\Big(\big\|\sqrt n\,(\hat h-h_{\mu_n,\lambda_n})-Z\big\|_{H_x}>K n^{-a}\tilde m_n^{1/2}\Big)\le\frac1n .$$
--
--   This is Theorem 2 (Gaussian approximation) at $\eta=1/n$, combined with the rate calculus of Appendix I.2: under Tables 2 and 3 the coupling error $Q$ is $O(n^{-\varepsilon})$ relative to the variance scale $L\asymp\tilde m^{1/2}$.
--
--   **Formalization Note.** The coupling is a probability measure on (samples) $\times H_x$ whose marginals are the i.i.d. sample law and a Gaussian law with covariance `SigmaU`. The event is written in complement form, which needs no measurability of the estimator.
-- source:
--   Lob, Singh and Vijaykumar, arXiv:2511.21603v3, https://arxiv.org/abs/2511.21603, Theorem 2 (p. 18), Theorem G.1 (Appendix G), and the rate verification of Appendix I.2 with Tables 2-3 (pp. 98-103); used in the proof of Theorem 1, Appendix I.3, pp. 103-104.

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory
open Filter UniformKIV

theorem UniformKIV.gaussian_coupling_asymptotic {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar σlow : ℝ) (hM : Standing M κx κz σbar)
    (hNF : NoiseFloor M σlow)
    (α : ℝ) (w0 : Hx) (hA1 : SourceCond M α w0) (β r : ℝ) (hA2 : LinkCond M β r)
    (hWS : ∀ f : Hx, ∃ u : Hz, condExp zSigma M.P (fun o => ⟪f, M.ψ o.2.1⟫_ℝ) =ᵐ[M.P]
      fun o => ⟪u, M.ϕ o.1⟫_ℝ)
    (ρx ρz ωx ωz clx cux clz cuz : ℝ)
    (hGx : PolyDecay (Sx M) ρx ωx clx cux) (hGz : PolyDecay (Sz M) ρz ωz clz cuz)
    (ι : ℝ) (hι0 : 0 < ι) (hι1 : ι ≤ 1)
    (μ lam : ℕ → ℝ)
    (hregime : ∀ n, lam n = μ n ^ ι)
    (hA3 : ∃ cm : ℝ, ∀ n, StrongInstrument M (μ n) (lam n) cm ρx)
    (hD1 : ∃ c1 c2 : ℝ, ∀ n, AssumptionD1 α (μ n) (lam n) c1 c2)
    (hbias : ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → μ n ^ β * r < lam n ^ ((1 : ℝ) / 2))
    (hTable2 : ∃ ε > (0 : ℝ), ∃ K > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (1 + ε) ≤ K * lam n ^ (-(ρx + 2 * α)) ∧
      μ n ^ (-1 : ℝ) * lam n ^ (-(3 * ρx - 3)) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-1 : ℝ) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-4 : ℝ) * lam n ^ (2 * α - 2 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(1 + 2 * ρz)) * lam n ^ (2 * α - 1 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(1 + ρz)) * lam n ^ (-3 / 2 + ρx / 2) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-3 : ℝ) * lam n ^ (-2 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(3 / 2 + ρz)) * lam n ^ (α - 1 + ρx / 2) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-4 / 3 - 2 / 3 * ρz) * lam n ^ (-4 / 3 + ρx / 3) ≤ K * (n : ℝ) ^ (1 - ε))
    (hTable3 : 2 * ρx < 3 + 2 * α - 1 / ι ∧ ρx + 2 * α > 1 / ι ∧
      ι * (4 * α + 2 * ρx - 2) > 4 ∧ ι * (4 * α + 2 * ρx - 1) > 1 + 2 * ρz ∧
      ι * (4 * α + 3 * ρx - 3) > 2 * (1 + ρz) ∧ ι * (2 * α + 2 * ρx - 2) > 3 ∧
      ι * (6 * α + 3 * ρx - 2) > 3 + 2 * ρz ∧ ι * (6 * α + 4 * ρx - 4) > 2 * ρz + 4) :
    ∃ (a K : ℝ), 0 < a ∧ 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∃ (ν : Measure Hx) (π : Measure ((Fin n → 𝒵 × 𝒳 × ℝ) × Hx)),
        IsGaussianWithCov ν (SigmaU M (μ n) (lam n)) ∧ IsProbabilityMeasure π ∧
        π.map Prod.fst = sampleLaw M n ∧ π.map Prod.snd = ν ∧
        (π {p | K * (n : ℝ) ^ (-a) * Real.sqrt (mtilde M (μ n) (lam n)) <
          ‖Real.sqrt n • (hHat M n p.1 (μ n) (lam n) - hml M (μ n) (lam n)) - p.2‖}).toReal
          ≤ 1 / (n : ℝ) := by sorry
