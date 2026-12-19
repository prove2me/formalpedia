-- Prove2me | Theorems.hex_4b.hex_07.Thm_UniformKIV_localWidth_Sigma_asymptotic
-- name    : UniformKIV.localWidth_Sigma_asymptotic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:34:04.696134+00:00
-- url     : https://prove2.me/theorems/4b076438-0c2f-5b56-959d-4f12264df69f
-- title:
--   Local width of $\Sigma$: $\sigma(\Sigma,m)\lesssim\lambda^{-1}\sigma(S_x,m)$ (Lemma D.4, $m\ge1$)
-- statement:
--   Assume the hypotheses of Theorem 1 as corrected in this mission: the standing assumptions, the noise floor, Assumptions 1–3, the well-specified first stage, polynomial spectral decay of $S_x$ and $S_z$, the regime $\lambda_n=\mu_n^{\iota}$ with $\iota\in(0,1]$, Assumption D.1, $\mu_n^\beta r<\lambda_n^{1/2}$ eventually, and the restrictions of Tables 2 and 3. Write $U_n=U(\mu_n,\lambda_n)$ for the influence summand and $\Sigma_n=E(U_n\otimes U_n^*)$ for its covariance.
--
--   Then there is a constant $C>0$ such that, for all sufficiently large $n$ and every integer $m\ge1$,
--
--   $$\sigma(\Sigma_n,m)\le\frac{C}{\lambda_n}\,\sigma(S_x,m).$$
--
--   This is the $m\ge1$ part of Lemma D.4. The proof establishes the Loewner bound $\Sigma\preceq c\,T_{\mu,\lambda}^{-1}S_xT_{\mu,\lambda}^{-1}$, whose constant $c$ involves $\bar\sigma^2$ and the bias quantities $\bar u,\bar w$, which stay bounded under Assumption D.1. It then applies Weyl's monotonicity and $\nu_s(ABA^*)\le\|A\|_{op}^2\nu_s(B)$ with $\|T_{\mu,\lambda}^{-1}\|_{op}\le1/\lambda$. It feeds the term $\sigma(\Sigma,m)$ of the coupling bound into $Q_\bullet$.
--
--   **Formalization Note.** The constant $C$ is not pinned to the paper's $2\bar\sigma$, which needs $c_2$ small in Assumption D.1. Only its existence matters for the asymptotic argument.
-- source:
--   Lob, Singh and Vijaykumar, arXiv:2511.21603v3, https://arxiv.org/abs/2511.21603, Lemma D.4 (p. 49), m >= 1 part and its proof (pp. 50-51); used in the proof of Theorem G.1 (p. 93).

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory
open Filter UniformKIV

theorem UniformKIV.localWidth_Sigma_asymptotic {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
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
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 1 ≤ m →
      localWidth (SigmaU M (μ n) (lam n)) m ≤ C / lam n * localWidth (Sx M) m := by sorry
