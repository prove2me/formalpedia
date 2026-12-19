-- Prove2me | Theorems.hex_8e.hex_9e.Thm_UniformKIV_proposition_2
-- name    : UniformKIV.proposition_2
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:26:10.724487+00:00
-- url     : https://prove2.me/theorems/8e9e9d34-5f52-5106-b0c5-09e624256b3f
-- title:
--   Variance lower bound (corrected: bias, strong-instrument and small-λ hypotheses added)
-- statement:
--   Under the hypotheses of Lemma D.2 (same thresholds $c_1^*,c_2^*,\lambda_0$, chosen before the model), for every centred Gaussian law $\nu$ on $H_x$ with covariance $\Sigma$ and every $\eta\in(0,1)$:
--   $\nu\{z:\|z\|\ge(\tfrac12\underline\sigma^2\tilde m(\lambda,\mu))^{1/2}-\{2+(2\log(1/\eta))^{1/2}\}(2\bar\sigma^2/\lambda)^{1/2}\}\ge1-\eta$.
--
--   Differences from the source:
--   - correction: Proposition 2 hypotheses (noise floor and Assumption D.1 only) → Assumptions 1–2 with r µ^β/λ^{1/2} ≤ δ̄ < 1 and ‖w0‖ ≤ W, Assumption 3, µ ≤ λ and λ ≤ λ0 added; reason: the proof (Lemma D.3) uses Lemma D.2, whose proof needs them
--   - reading: Assumption D.1 with c1, c2 > 0 (constants chosen appropriately, p. 46) → Assumption D.1 with c1 ≤ c1*, c2 ≤ c2* for thresholds c1*, c2* > 0 depending only on the fixed constants; reason: the proof needs c2 'chosen appropriately' and c1 small enough that w̄² ≤ C_σ (pp. 46, 50)
--   - encoding: a Gaussian random element Z ∈ H_x with covariance Σ, 'with probability 1-η' → any law ν whose projections ⟪·,h⟫ are N(0, ⟪h,Σh⟫); ν{…} ≥ 1-η; reason: this characterises centred Gaussian measures
--   - encoding: RKHSs H_x, H_z of kernels k_x, k_z with h(x) = ⟨h, k_x(x,·)⟩ → separable real Hilbert spaces H_x, H_z with measurable feature maps ψ, ϕ whose spans are dense; h(x) = ⟪h, ψ(x)⟫; reason: every RKHS is such a space with its canonical feature map, and only inner products of features enter the paper
-- source:
--   Lob, Singh and Vijaykumar, Uniform inference for kernel instrumental variable regression, arXiv:2511.21603v3, Proposition 2, p. 21

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory

namespace UniformKIV

universe u₁ u₂ u₃ u₄

/-- **Proposition 2** (Variance lower bound) — corrected. Lob, Singh and Vijaykumar, *Uniform
inference for kernel instrumental variable regression*, arXiv:2511.21603v3, Proposition 2, p. 21
(PDF 21; proof as Lemma D.3, pp. 47–49).

Let `Z ∈ H_x` be Gaussian with covariance `Σ`, suppose `E(ε_i² | Z_i) ≥ σ̲²` a.s. and set `(λ,µ)`
according to the weak regularity conditions (Assumption D.1, footnote 10). Then with probability
`1 - η`, `‖Z‖ ≥ (½ σ̲² m̃(λ,µ))^{1/2} - {2 + (2 log(1/η))^{1/2}}(2σ̄²/λ)^{1/2}`.

**Formalization Note.** `Z` is any centred Gaussian law `ν` on `H_x` with covariance `Σ`
(`IsGaussianWithCov`); "with probability `1-η`" is `ν{…} ≥ 1 - η` for every `η ∈ (0,1)`.
Assumption D.1 is read with the constants "chosen appropriately", as the proof says (p. 46:
"this holds for `c2` chosen appropriately"; `c1` must make `w̄² ≤ C_σ`): there are thresholds
`c1*, c2* > 0`, depending only on the fixed constants, such that the result holds whenever D.1
holds with `c1 ≤ c1*`, `c2 ≤ c2*`. (the constant `2` in `2σ̄²` is Lemma D.3's `C_op = 1 + c2κx²/κz² ≤ 2`, which
needs `c2 ≤ κz²/κx²`). As for Lemma D.2 (used in the proof), Assumptions 1, 2 (bias ratio
`≤ δ̄ < 1`, `‖w0‖ ≤ W`), Assumption 3 and a threshold `λ ≤ λ0` are added hypotheses. -/
theorem proposition_2 :
    ∀ (κx κz σbar σlow α β r W δbar cm ρx : ℝ), 0 ≤ δbar → δbar < 1 → 1 < ρx →
    ∃ c1s > (0 : ℝ), ∃ c2s > (0 : ℝ), ∃ lam0 > (0 : ℝ),
    ∀ {𝒵 : Type u₁} {𝒳 : Type u₂} {Hx : Type u₃} {Hz : Type u₄}
      [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
      [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
      [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
      [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
      [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
      (M : KIVModel 𝒵 𝒳 Hx Hz), Standing M κx κz σbar → NoiseFloor M σlow →
      ∀ w0 : Hx, SourceCond M α w0 → ‖w0‖ ≤ W → LinkCond M β r →
      ∀ (μ lam c1 c2 : ℝ), AssumptionD1 α μ lam c1 c2 → c1 ≤ c1s → c2 ≤ c2s →
        lam ≤ lam0 → μ ≤ lam → r * μ ^ β ≤ δbar * lam ^ ((1 : ℝ) / 2) →
        StrongInstrument M μ lam cm ρx →
        ∀ ν : Measure Hx, IsGaussianWithCov ν (SigmaU M μ lam) →
        ∀ η : ℝ, 0 < η → η < 1 →
          1 - η ≤ (ν {z : Hx | Real.sqrt ((1 / 2) * σlow ^ 2 * mtilde M μ lam) -
              (2 + Real.sqrt (2 * Real.log (1 / η))) * Real.sqrt (2 * σbar ^ 2 / lam) ≤ ‖z‖}).toReal
  := by sorry

end UniformKIV
