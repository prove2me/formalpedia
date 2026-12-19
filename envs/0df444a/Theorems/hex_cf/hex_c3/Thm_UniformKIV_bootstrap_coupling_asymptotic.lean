-- Prove2me | Theorems.hex_cf.hex_c3.Thm_UniformKIV_bootstrap_coupling_asymptotic
-- name    : UniformKIV.bootstrap_coupling_asymptotic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:53:07.738912+00:00
-- url     : https://prove2.me/theorems/cfc37de1-0948-57c9-b6c8-d4c98e33860f
-- title:
--   Conditional Gaussian coupling of the KIV bootstrap at polynomial relative accuracy
-- statement:
--   Assume the hypotheses of Theorem 1 as corrected in this mission (including the well-specified first stage), and let $\Sigma_n$ and $\tilde m_n$ be as in the Gaussian coupling. Then there are constants $a,K>0$ such that for all sufficiently large $n$ the following holds.
--
--   For every centred Gaussian law $\nu$ on $H_x$ with covariance $\Sigma_n$ there is a Markov kernel assigning to each sample $D$ a joint law of the multipliers $(h_{ij})$ and an element $Z'\in H_x$, with the multipliers i.i.d. $N(0,1)$ and $Z'\sim\nu$ given $D$, such that
--
--   $$P_D\Big[\,P\big(\|Z'-B\|_{H_x}>Kn^{-a}\tilde m_n^{1/2}\,\big|\,D\big)>\tfrac1n\Big]\le\frac1n ,$$
--
--   where $B=\frac1n\sum_{i,j}(\hat V_i-\hat V_j)h_{ij}/\sqrt2$ is the feasible bootstrap of Algorithm 2.
--
--   This is Theorem 3 (bootstrap approximation, together with the feasible-bootstrap Theorem F.1) at $\eta=1/n$, with the rate verification of Appendix I.2: the bootstrap error $R$ is $O(n^{-\varepsilon})$ relative to $L\asymp\tilde m^{1/2}$.
--
--   **Formalization Note.** The Gaussian law is fixed in advance, which is equivalent to the paper's form because a centred Gaussian law on a separable Hilbert space is determined by its covariance. Both events are written in complement form.
-- source:
--   Lob, Singh and Vijaykumar, arXiv:2511.21603v3, https://arxiv.org/abs/2511.21603, Theorem 3 (p. 19), Theorems F.1 and H.1 (Appendices F and H), and the rate verification of Appendix I.2 with Tables 2-3 (pp. 98-103); used in Appendix I.3, pp. 103-104.

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory
open Filter UniformKIV

theorem UniformKIV.bootstrap_coupling_asymptotic {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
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
      ∀ ν : Measure Hx, IsGaussianWithCov ν (SigmaU M (μ n) (lam n)) →
      ∃ κ : Kernel (Fin n → 𝒵 × 𝒳 × ℝ) ((Fin n → Fin n → ℝ) × Hx),
        IsMarkovKernel κ ∧ (∀ D, (κ D).map Prod.fst = multLaw n) ∧
        (∀ D, (κ D).map Prod.snd = ν) ∧
        (sampleLaw M n {D | 1 / (n : ℝ) < (κ D {p | K * (n : ℝ) ^ (-a) * Real.sqrt (mtilde M (μ n) (lam n)) <
          ‖p.2 - bootB M n D (μ n) (lam n) p.1‖}).toReal}).toReal ≤ 1 / (n : ℝ) := by sorry
