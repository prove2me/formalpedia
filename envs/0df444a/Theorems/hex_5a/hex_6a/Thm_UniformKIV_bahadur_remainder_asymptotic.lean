-- Prove2me | Theorems.hex_5a.hex_6a.Thm_UniformKIV_bahadur_remainder_asymptotic
-- name    : UniformKIV.bahadur_remainder_asymptotic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:23:18.839035+00:00
-- url     : https://prove2.me/theorems/5a6aee82-31ec-5544-9ea0-d545c6f2aedd
-- title:
--   Bahadur remainder of $\sqrt n(\hat h-h_{\mu,\lambda})$ is $o(\tilde m^{1/2})$ with probability $1-1/(2n)$
-- statement:
--   Assume the hypotheses of Theorem 1 as corrected in this mission: the standing assumptions, the conditional noise floor, the source condition (Assumption 1), the link condition (Assumption 2), the well-specified first stage, polynomial spectral decay of $S_x$ and $S_z$ with exponents $\rho_x,\rho_z$, the regime $\lambda_n=\mu_n^{\iota}$ with $\iota\in(0,1]$, the strong-instrument condition $\tilde m(\lambda_n,\mu_n)\ge c_m\lambda_n^{-\rho_x}$ (Assumption 3), Assumption D.1, $\mu_n^\beta r<\lambda_n^{1/2}$ eventually, and the sample-size and exponent restrictions of Tables 2 and 3. Write $U_n=U(\mu_n,\lambda_n)$ for the influence summand, $\Sigma_n=E(U_n\otimes U_n^*)$ and $\tilde m_n=\tilde m(\lambda_n,\mu_n)$.
--
--   Then there are constants $a,K>0$ such that, for all sufficiently large $n$, the i.i.d. sample $D=(D_1,\dots,D_n)$ satisfies
--
--   $$P\Big(\Big\|\sqrt n\,(\hat h-h_{\mu_n,\lambda_n})-\frac1{\sqrt n}\sum_{i=1}^n U_n(D_i)\Big\|_{H_x}>K n^{-a}\tilde m_n^{1/2}\Big)\le\frac1{2n}.$$
--
--   This is the first step of the proof of Theorem G.1: the Bahadur representation (Theorem E.1) at confidence level $\eta\asymp 1/n$, with $\sqrt n\{V(n,\mu,\lambda,\eta)+B(n,\mu,\lambda,\eta,h_0)\}$ evaluated under polynomial decay as in the proof of Theorem G.1. The four resulting terms make up $Q_{\mathrm{res}}$, and the conditions $Q^{(1)}_{\mathrm{res}},\dots,Q^{(4)}_{\mathrm{res}}\ll L$ of Appendix I.2 make them polynomially smaller than $L\asymp\tilde m_n^{1/2}$.
--
--   **Formalization Note.** The event is written in complement form with the outer measure, so no measurability of the estimator is needed.
-- source:
--   Lob, Singh and Vijaykumar, arXiv:2511.21603v3, https://arxiv.org/abs/2511.21603: proof of Theorem G.1 (Appendix G, pp. 92-93), first display, which uses Theorem E.1 (Bahadur representation, p. 68), together with the Q_res conditions of Appendix I.2 and Tables 2-3 (pp. 100-103).

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory
open Filter UniformKIV

theorem UniformKIV.bahadur_remainder_asymptotic {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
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
      (sampleLaw M n {D | K * (n : ℝ) ^ (-a) * Real.sqrt (mtilde M (μ n) (lam n)) <
          ‖Real.sqrt n • (hHat M n D (μ n) (lam n) - hml M (μ n) (lam n)) -
            (Real.sqrt n)⁻¹ • ∑ i, U M (μ n) (lam n) (D i)‖}).toReal ≤ 1 / (2 * (n : ℝ)) := by sorry
