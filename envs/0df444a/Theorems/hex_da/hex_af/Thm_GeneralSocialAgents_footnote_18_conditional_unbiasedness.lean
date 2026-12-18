-- Prove2me | Theorems.hex_da.hex_af.Thm_GeneralSocialAgents_footnote_18_conditional_unbiasedness
-- name    : GeneralSocialAgents.footnote_18_conditional_unbiasedness
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:39.421137+00:00
-- url     : https://prove2.me/theorems/daafe402-7334-53d5-8fca-575c1ad42e9e
-- title:
--   Footnote 18 — conditional unbiasedness E[Λ̂_s | s] = Λ(s) and E[Λ̄_S | S] = (1/n)Σ Λ(s)
-- statement:
--   Under Assumptions 1–3, with $m_x\ge1$ human responses at every setting: for every draw $i$, $\hat\Lambda_{s_i}$ is integrable and $\mathbb E[\hat\Lambda_{s_i}\mid s_i]=\Lambda(s_i)$ almost surely; and for every $n\ge1$, $\bar\Lambda_S$ is integrable and $\mathbb E[\bar\Lambda_S\mid s_0,\dots,s_{n-1}]=\frac1n\sum_{i<n}\Lambda(s_i)$ almost surely.
--
--   Differences from the source:
--   - reading: S = {s1, …, sn} ⊂ X "randomly sampled from π" (Assumption 1), with n → ∞ over a finite X → settings are an i.i.d. sequence s_0, s_1, … with law π (drawn with replacement); a repeated setting is a new cell with fresh responses; reason: footnote 18 takes "expectation over the i.i.d. draw of the settings"; n → ∞ over a finite X is impossible without replacement
--   - reading: Assumption 2: humans randomly assigned; responses within a setting are independent draws from P(y|s) → the cells (s_i, (y_{i,j})_j) are mutually independent across i, each with law π.bind (x ↦ δ_x ⊗ P(·|x)^{⊗ℕ}) (IsSamplingModel); reason: the proof treats the Λ̂_{s_i} as i.i.d.; this is exactly the independence the proof uses, and nothing stronger
--   - encoding: y_{s,1}, …, y_{s,m_s}, settings s_1, …, s_n, sums from 1 → 0-based indices: responses y_{i,0}, …, y_{i,m(s_i)−1} of an infinite i.i.d. sequence, draws i < n; reason: index shift; the unused responses j ≥ m(s_i) do not enter any estimator
--   - encoding: E[Λ̂_s | s] = Λ(s), E[Λ̄_S | S] = (1/n)Σ_{s∈S}Λ(s) → Λ̂_{s_i} and Λ̄_S are integrable and their conditional expectations given σ(s_i), resp. σ(s_0,…,s_{n−1}), equal Λ(s_i), resp. (1/n)Σ_{i<n}Λ(s_i), almost surely; reason: conditional expectations are a.s. defined; Lean's condExp is 0 for non-integrable functions, and the footnote's Regularity paragraph asserts that all moments used exist
-- source:
--   arXiv:2508.17407v5, footnote 18 (proof of Proposition 1), p. 24 (PDF 25)

import Definitions.hex_a4.hex_31.Def_GeneralSocialAgents_IsSamplingModel

namespace GeneralSocialAgents

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Footnote 18 (proof of Proposition 1), p. 24 (PDF 25): "For any setting `s`, Assumption 2
implies `E[Λ̂_s | s] = Λ(s)`. Hence `E[Λ̄_S | S] = (1/n) ∑_{s∈S} Λ(s)`."
Under Assumptions 1–3 with `m_x ≥ 1`: for every draw `i`, `Λ̂_{s_i}` is integrable and
`E[Λ̂_{s_i} | s_i] = Λ(s_i)` a.s.; for every `n ≥ 1`, `Λ̄_S` is integrable and
`E[Λ̄_S | s_0, …, s_{n−1}] = (1/n) ∑_{i<n} Λ(s_i)` a.s. -/
theorem footnote_18_conditional_unbiasedness
    {X Y Ω : Type*} [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Countable Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (π : PMF X) (P Q₁ Q₂ : X → PMF Y) (m : X → ℕ) (s : ℕ → Ω → X) (y : ℕ → ℕ → Ω → Y)
    (hm : ∀ x, 1 ≤ m x) (hπ : FullSupport π) (hA3 : Assumption3 π P Q₁ Q₂)
    (hS : IsSamplingModel μ π P s y) :
    (∀ i, Integrable (LambdaHat Q₁ Q₂ m s y i) μ ∧
      μ[LambdaHat Q₁ Q₂ m s y i | MeasurableSpace.comap (s i) inferInstance]
        =ᵐ[μ] fun ω => Lambda P Q₁ Q₂ (s i ω)) ∧
    (∀ n, 1 ≤ n → Integrable (LambdaBarS Q₁ Q₂ m s y n) μ ∧
      μ[LambdaBarS Q₁ Q₂ m s y n | ⨆ i ∈ Finset.range n, MeasurableSpace.comap (s i) inferInstance]
        =ᵐ[μ] fun ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Lambda P Q₁ Q₂ (s i ω)) := by sorry

end GeneralSocialAgents
