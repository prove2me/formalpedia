-- Prove2me | Theorems.hex_9b.hex_22.Thm_UniformKIV_theorem_H_1
-- name    : UniformKIV.theorem_H_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:26:02.140686+00:00
-- url     : https://prove2.me/theorems/9b22c5dd-eb44-50d1-911a-489fb277a947
-- title:
--   Bootstrap approximation, appendix form (corrected: Assumptions D.1 and 3 added)
-- statement:
--   There are $C,c_1^*,c_2^*>0$ depending only on the fixed constants such that, for every model with the standing conditions, polynomial decay, Assumptions 1–2 (bias ratio $\le\bar\delta<1$, $\|w_0\|\le W$), $\mu\le\lambda$, Assumption D.1 ($c_1\le c_1^*$, $c_2\le c_2^*$), Assumption 3, Assumption H.1, $\eta\in(0,1)$ and $\|U_i\|\le\tilde M/\sqrt{\lambda\mu}$ a.s.: there is a random element $Z$ whose conditional law given the data is Gaussian with covariance $\Sigma$ (jointly with the multipliers) such that with probability at least $1-\eta$ over the data,
--   $P[\|B-Z\|\le C\{\tilde M\,l(\eta/3)^{3/2}R_\bullet(n,\lambda,\mu)+R_{res}\}\mid D]\ge1-\eta$.
--
--   Differences from the source:
--   - correction: Theorem H.1 / Theorem 3 hypotheses (no Assumptions D.1, 3) → Assumptions D.1 (thresholds c1 ≤ c1*, c2 ≤ c2*) and 3 (m̃ ≥ c_m λ^{-ρx}) added; reason: the proof bounds σ(Σ,0) and σ(Σ,m) by Lemma D.4, whose hypotheses are Assumptions D.1 and 3
--   - reading: the conditions of Proposition 1 / assumptions for the bias upper bound ("Proposition C.4") → Assumptions 1–2 with r µ^β/λ^{1/2} ≤ δ̄ < 1 and ‖w0‖ ≤ W (δ̄, W fixed constants); reason: "Proposition C.4" is Lemma C.4; a uniform constant needs the ratio bounded away from 1 and ‖T^{-α}h0‖ bounded
--   - reading: ν_s(S_x) ≍ ω_x s^{-1/(ρx-1)}, ν_s(S_z) ≍ ω_z s^{-1/(ρz-1)} (Assumptions G.1–G.2, ρ ∈ [1,2]) → PolyDecay with the two constants of ≍ explicit and ρ ∈ (1,2]; reason: ρ = 1 makes the exponent undefined; the constants of ≍ are part of the decay's constants
--   - reading: ‖U_i‖ ≲ 1/√(λµ), with M̃ in the bound → ‖U_i‖ ≤ M̃/√(λµ) almost surely, M̃ > 0 the constant appearing in the conclusion; reason: "M̃ encompasses all constants in the upper bound" (p. 93)
--   - reading: Z with conditional distribution given U Gaussian with covariance Σ; P[· | U] ≥ 1-η with probability 1-η → a Markov kernel from samples to (multipliers, Z) with multiplier marginal multLaw n and Gaussian(Σ) Z-marginal for every sample; the data event of probability ≥ 1-η on which the kernel probability of the coupling inequality is ≥ 1-η; reason: the data D determine U_1..U_n and the bootstrap summands, so conditioning on U is conditioning on D
--   - reading: ≲ (inequality up to a suppressed constant) → ≤ C · with one C > 0 quantified before the model, depending only on the fixed constants; reason: the proofs suppress only constants depending on the fixed constants; trap 8 order
--   - reading: the maintained conditions of Section 2.1 and the standing restriction µ ≤ λ ≤ 1 (p. 12) → hypotheses Standing M κx κz σ̄ and µ ≤ λ; λ < 1 is part of Assumption D.1; reason: the paper imposes these throughout (pp. 5–6, 12)
--   - encoding: RKHSs H_x, H_z of kernels k_x, k_z with h(x) = ⟨h, k_x(x,·)⟩ → separable real Hilbert spaces H_x, H_z with measurable feature maps ψ, ϕ whose spans are dense; h(x) = ⟪h, ψ(x)⟫; reason: every RKHS is such a space with its canonical feature map, and only inner products of features enter the paper
-- source:
--   Lob, Singh and Vijaykumar, Uniform inference for kernel instrumental variable regression, arXiv:2511.21603v3, Theorem H.1, p. 96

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

/-- **Theorem H.1** (Bootstrap approximation) — corrected. Lob, Singh and Vijaykumar, *Uniform
inference for kernel instrumental variable regression*, arXiv:2511.21603v3, Theorem H.1,
pp. 96–97 (PDF 96–97).

Suppose Assumptions H.1, G.1, G.2 and the bias assumptions hold, with `(λ,µ)` chosen according to
Corollary D.1 so that `‖U_i‖ ≲ 1/√(λµ)`. Then there is a random element `Z ∈ H_x` whose
conditional distribution given `U` is Gaussian with covariance `Σ` such that with probability
`1-η`, `P[‖B - Z‖ ≲ M̃ l(η/3)^{3/2} R•(n,λ,µ) + R_res | U] ≥ 1-η`.

**Formalization Note.** `≲` is `≤ C ·` with `C > 0` chosen before the model, depending only on the fixed
constants; `M̃` is the constant of the hypothesis `‖U_i‖ ≤ M̃/√(λµ)` a.s. The two-level statement
is kept: an event of the data of probability `≥ 1-η` on which the conditional probability, given
the data, of the coupling inequality is `≥ 1-η`. "Conditional distribution given `U`" is read as
given the data `D` (which determine `U_1, …, U_n` and the bootstrap's summands): a Markov kernel
`κ` from samples to (multipliers, `Z`) whose first marginal is the multiplier law (independent of
the data, as in the bootstrap) and whose second marginal is Gaussian with covariance `Σ` for every
sample. Correction: the proof bounds `σ(Σ,0)` and `σ(Σ,m)` by Lemma D.4, whose hypotheses are
Assumptions D.1 and 3; both are added (D.1 with thresholds `c1 ≤ c1*`, `c2 ≤ c2*`). The bias assumptions are Assumptions 1–2 with
`r µ^β/λ^{1/2} ≤ δ̄ < 1`, `‖w0‖ ≤ W`; Assumption H.1 uses `l(η)` at the statement's `η`. -/
theorem theorem_H_1 :
    ∀ (κx κz σbar α β r W δbar ρx ρz ωx ωz clx cux clz cuz cm : ℝ), 0 ≤ δbar → δbar < 1 →
    ∃ C > (0 : ℝ), ∃ c1s > (0 : ℝ), ∃ c2s > (0 : ℝ),
    ∀ {𝒵 : Type u₁} {𝒳 : Type u₂} {Hx : Type u₃} {Hz : Type u₄}
      [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
      [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
      [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
      [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
      [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
      (M : KIVModel 𝒵 𝒳 Hx Hz), Standing M κx κz σbar →
      PolyDecay (Sx M) ρx ωx clx cux → PolyDecay (Sz M) ρz ωz clz cuz →
      ∀ w0 : Hx, SourceCond M α w0 → ‖w0‖ ≤ W → LinkCond M β r →
      ∀ (n : ℕ) (μ lam η Mt c1 c2 : ℝ), μ ≤ lam → 0 < η → η < 1 →
        r * μ ^ β ≤ δbar * lam ^ ((1 : ℝ) / 2) →
        AssumptionD1 α μ lam c1 c2 → c1 ≤ c1s → c2 ≤ c2s → StrongInstrument M μ lam cm ρx →
        AssumptionH1 M κx κz n μ lam η →
        0 < Mt → (∀ᵐ o ∂M.P, ‖U M μ lam o‖ ≤ Mt / Real.sqrt (lam * μ)) →
        ∃ κ : Kernel (Fin n → 𝒵 × 𝒳 × ℝ) ((Fin n → Fin n → ℝ) × Hx),
          IsMarkovKernel κ ∧ (∀ D, (κ D).map Prod.fst = multLaw n) ∧
          (∀ D, IsGaussianWithCov ((κ D).map Prod.snd) (SigmaU M μ lam)) ∧
          1 - η ≤ (sampleLaw M n {D | 1 - η ≤ (κ D {p | ‖bootB M n D μ lam p.1 - p.2‖ ≤
            C * (Mt * lfun (η / 3) ^ ((3 : ℝ) / 2) * Rdot M n μ lam +
              RresH1 M n μ lam η)}).toReal}).toReal := by sorry

end UniformKIV
