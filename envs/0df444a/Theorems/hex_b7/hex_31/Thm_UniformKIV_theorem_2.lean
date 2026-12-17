-- Prove2me | Theorems.hex_b7.hex_31.Thm_UniformKIV_theorem_2
-- name    : UniformKIV.theorem_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:25:47.218485+00:00
-- url     : https://prove2.me/theorems/b7312be1-c9cc-5cb2-8651-6635d51b4744
-- title:
--   Gaussian approximation (corrected: Assumption D.1 added)
-- statement:
--   With constants $C,c_1^*,c_2^*>0$ and hypotheses as in Theorem G.1, there is a Gaussian random element $Z\in H_x$ with covariance $\Sigma$, coupled with the data, such that with probability at least $1-\eta$,
--   $\|n^{1/2}(\hat h-h_{\mu,\lambda})-Z\|\le C\{Q_\bullet\tilde M\log(36/\eta)+Q_{res}\}$.
--
--   Differences from the source:
--   - correction: Theorem G.1 / Theorem 2 hypotheses (no Assumption D.1) → Assumption D.1 added, with thresholds c1 ≤ c1*, c2 ≤ c2*; reason: the proof bounds the local widths σ(Σ,m) by Lemma D.4, whose hypotheses include Assumption D.1
--   - reading: the conditions of Proposition 1 / assumptions for the bias upper bound ("Proposition C.4") → Assumptions 1–2 with r µ^β/λ^{1/2} ≤ δ̄ < 1 and ‖w0‖ ≤ W (δ̄, W fixed constants); reason: "Proposition C.4" is Lemma C.4; a uniform constant needs the ratio bounded away from 1 and ‖T^{-α}h0‖ bounded
--   - reading: ν_s(S_x) ≍ ω_x s^{-1/(ρx-1)}, ν_s(S_z) ≍ ω_z s^{-1/(ρz-1)} (Assumptions G.1–G.2, ρ ∈ [1,2]) → PolyDecay with the two constants of ≍ explicit and ρ ∈ (1,2]; reason: ρ = 1 makes the exponent undefined; the constants of ≍ are part of the decay's constants
--   - reading: n sufficiently large → Assumption D.2, every l(·) evaluated at the statement's η; reason: Assumption D.2 is the paper's sample-size condition
--   - reading: ‖U_i‖ ≲ 1/√(λµ), with M̃ in the bound → ‖U_i‖ ≤ M̃/√(λµ) almost surely, M̃ > 0 the constant appearing in the conclusion; reason: "M̃ encompasses all constants in the upper bound" (p. 93)
--   - reading: ≲ (inequality up to a suppressed constant) → ≤ C · with one C > 0 quantified before the model, depending only on the fixed constants; reason: the proofs suppress only constants depending on the fixed constants; trap 8 order
--   - reading: the maintained conditions of Section 2.1 and the standing restriction µ ≤ λ ≤ 1 (p. 12) → hypotheses Standing M κx κz σ̄ and µ ≤ λ; λ < 1 is part of Assumption D.1; reason: the paper imposes these throughout (pp. 5–6, 12)
--   - encoding: there exists a Gaussian random element Z → a coupling π of the sample law with a Gaussian law ν of covariance Σ; reason: Z must live on the data's probability space
--   - encoding: RKHSs H_x, H_z of kernels k_x, k_z with h(x) = ⟨h, k_x(x,·)⟩ → separable real Hilbert spaces H_x, H_z with measurable feature maps ψ, ϕ whose spans are dense; h(x) = ⟪h, ψ(x)⟫; reason: every RKHS is such a space with its canonical feature map, and only inner products of features enter the paper
-- source:
--   Lob, Singh and Vijaykumar, Uniform inference for kernel instrumental variable regression, arXiv:2511.21603v3, Theorem 2, p. 18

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

/-- **Theorem 2** (Gaussian approximation) — corrected. Lob, Singh and Vijaykumar, *Uniform
inference for kernel instrumental variable regression*, arXiv:2511.21603v3, Theorem 2, p. 18
(PDF 18).

Under the conditions of Proposition 1, `ν_s(S_x) ≍ ωx s^{-1/(ρx-1)}`, `ν_s(S_z) ≍ ωz s^{-1/(ρz-1)}`,
`(λ,µ)` with `‖U_i‖ ≲ 1/√(λµ)` and `n` sufficiently large, there is a Gaussian random element
`Z ∈ H_x` with covariance `Σ` such that with probability `1-η`,
`‖n^{1/2}(ĥ - h_{µ,λ}) - Z‖ ≲ Q• M̃ log(36/η) + Q_res`.

**Formalization Note.** `≲` is `≤ C ·` with `C > 0` chosen before the model, depending only on the fixed
constants. `M̃` is the constant of the hypothesis `‖U_i‖ ≲ 1/√(λµ)`, made explicit as
`‖U_i‖ ≤ M̃/√(λµ)` a.s. ("`M̃` encompasses all constants in the upper bound", p. 93). The
"conditions of Proposition 1"/"assumptions for the bias upper bound" (Lemma C.4; "Proposition C.4"
is a typo for it) are Assumptions 1–2 with `r µ^β/λ^{1/2} ≤ δ̄ < 1` and `‖w0‖ ≤ W`; the decay
conditions are `PolyDecay` with explicit `≍` constants; "n sufficiently large" is Assumption D.2,
with every `l(·)` evaluated at the statement's `η`. Correction: the proof bounds `σ(Σ,m)` by
Lemma D.4, whose hypotheses include Assumption D.1; it is added, read with thresholds
`c1 ≤ c1*`, `c2 ≤ c2*` as in Lemma D.4. "There exists `Z`" is a coupling `π` of the sample
law with a Gaussian law `ν` of covariance `Σ` (`Z` on the probability space of the data). -/
theorem theorem_2 :
    ∀ (κx κz σbar α β r W δbar ρx ρz ωx ωz clx cux clz cuz : ℝ), 0 ≤ δbar → δbar < 1 →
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
        AssumptionD1 α μ lam c1 c2 → c1 ≤ c1s → c2 ≤ c2s →
        AssumptionD2 M κx κz n μ lam η →
        0 < Mt → (∀ᵐ o ∂M.P, ‖U M μ lam o‖ ≤ Mt / Real.sqrt (lam * μ)) →
        ∃ (ν : Measure Hx) (π : Measure ((Fin n → 𝒵 × 𝒳 × ℝ) × Hx)),
          IsGaussianWithCov ν (SigmaU M μ lam) ∧ IsProbabilityMeasure π ∧
          π.map Prod.fst = sampleLaw M n ∧ π.map Prod.snd = ν ∧
          1 - η ≤ (π {p | ‖Real.sqrt n • (hHat M n p.1 μ lam - hml M μ lam) - p.2‖ ≤
            C * (Qdot M n μ lam * Mt * Real.log (36 / η) + Qres M n μ lam η)}).toReal := by sorry

end UniformKIV
