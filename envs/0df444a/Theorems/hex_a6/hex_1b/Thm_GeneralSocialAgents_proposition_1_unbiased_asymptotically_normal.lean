-- Prove2me | Theorems.hex_a6.hex_1b.Thm_GeneralSocialAgents_proposition_1_unbiased_asymptotically_normal
-- name    : GeneralSocialAgents.proposition_1_unbiased_asymptotically_normal
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:34.291768+00:00
-- url     : https://prove2.me/theorems/a61b78f2-6d5e-5d2b-8648-21887fe0e92b
-- title:
--   Proposition 1 — unbiasedness and asymptotic normality of Λ̄_S
-- statement:
--   Suppose Assumptions 1–3 hold: settings are i.i.d. draws from a full-support $\pi$ on the finite pool $X$; each draw $s_i$ carries $m(s_i)\ge1$ human responses, i.i.d. from $P(\cdot\mid s_i)$ given $s_i$, independently across draws; the predictive pmfs are positive wherever $P(y\mid x)>0$ and the squared log ratio has finite expectation. Then for every $n\ge1$, $\mathbb E[\bar\Lambda_S]=\bar\Lambda$, and $\sqrt n(\bar\Lambda_S-\bar\Lambda)$ converges in distribution to $N(0,\sigma^2)$ with $\sigma^2=\mathrm{Var}_{x\sim\pi}[\Lambda(x)]+\mathbb E_{x\sim\pi}[V_x/m_x]$ (the Dirac mass at $0$ when $\sigma^2=0$).
--
--   Differences from the source:
--   - reading: S = {s1, …, sn} ⊂ X "randomly sampled from π" (Assumption 1), with n → ∞ over a finite X → settings are an i.i.d. sequence s_0, s_1, … with law π (drawn with replacement); a repeated setting is a new cell with fresh responses; reason: footnote 18 takes "expectation over the i.i.d. draw of the settings"; n → ∞ over a finite X is impossible without replacement
--   - reading: Assumption 2: humans randomly assigned; responses within a setting are independent draws from P(y|s) → the cells (s_i, (y_{i,j})_j) are mutually independent across i, each with law π.bind (x ↦ δ_x ⊗ P(·|x)^{⊗ℕ}) (IsSamplingModel); reason: the proof treats the Λ̂_{s_i} as i.i.d.; this is exactly the independence the proof uses, and nothing stronger
--   - encoding: y_{s,1}, …, y_{s,m_s}, settings s_1, …, s_n, sums from 1 → 0-based indices: responses y_{i,0}, …, y_{i,m(s_i)−1} of an infinite i.i.d. sequence, draws i < n; reason: index shift; the unused responses j ≥ m(s_i) do not enter any estimator
--   - encoding: E[Λ̄_S] = Λ̄; √n(Λ̄_S − Λ̄) →d N(0, σ²) → for every n ≥ 1, Λ̄_S is integrable with ∫ Λ̄_S dμ = Λ̄; TendstoInDistribution of √n(Λ̄_S − Λ̄) to the identity under gaussianReal 0 σ².toNNReal; reason: Lean's ∫ is 0 for non-integrable functions; σ² ≥ 0 so toNNReal changes nothing; gaussianReal 0 0 is the Dirac mass at 0, the paper's N(0, 0)
-- source:
--   arXiv:2508.17407v5, Proposition 1, p. 24 (PDF 25)

import Definitions.hex_a4.hex_31.Def_GeneralSocialAgents_IsSamplingModel

namespace GeneralSocialAgents

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

/-- Proposition 1 (Unbiasedness and asymptotic normality), p. 24 (PDF 25). "Suppose
Assumptions 1–3 hold. Then `E[Λ̄_S] = Λ̄` and `√n (Λ̄_S − Λ̄) →d N(0, σ²)`, where
`σ² = Var_{x∼π}[Λ(x)] + E_{x∼π}[(1/m_x) V_x]` and
`V_x = Var_{y∼P(·|x)}[log P̂_{θ′}(y | x) − log P̂_{θ″}(y | x)]`."
Settings are i.i.d. draws from `π` with full support, each draw carrying `m_x ≥ 1` i.i.d. human
responses from `P(·|x)`; for every `n ≥ 1`, `Λ̄_S` is integrable with mean `Λ̄`; and
`√n (Λ̄_S − Λ̄)` converges in distribution to `N(0, σ²)` (the Dirac mass at `0` when `σ² = 0`). -/
theorem proposition_1_unbiased_asymptotically_normal
    {X Y Ω : Type*} [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Countable Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (π : PMF X) (P Q₁ Q₂ : X → PMF Y) (m : X → ℕ) (s : ℕ → Ω → X) (y : ℕ → ℕ → Ω → Y)
    (hm : ∀ x, 1 ≤ m x) (hπ : FullSupport π) (hA3 : Assumption3 π P Q₁ Q₂)
    (hS : IsSamplingModel μ π P s y) :
    (∀ n, 1 ≤ n → Integrable (LambdaBarS Q₁ Q₂ m s y n) μ ∧
      ∫ ω, LambdaBarS Q₁ Q₂ m s y n ω ∂μ = LambdaBar π P Q₁ Q₂) ∧
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n * (LambdaBarS Q₁ Q₂ m s y n ω - LambdaBar π P Q₁ Q₂))
      atTop id (fun _ => μ) (gaussianReal 0 (sigmaSq π P Q₁ Q₂ m).toNNReal) := by sorry

end GeneralSocialAgents
