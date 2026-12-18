-- Prove2me | Theorems.hex_82.hex_9c.Thm_PriorAgnosticAgg_proposition_5_3
-- name    : PriorAgnosticAgg.proposition_5_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:32:02.872574+00:00
-- url     : https://prove2.me/theorems/829c32ff-537f-5185-b4cd-77df3706bee3
-- title:
--   Proposition 5.3 — known marginals: f_{0.656089, 0.498268} has worst-case regret below 0.0228 over CI structures
-- statement:
--   With known marginal forecast distributions, the generalized log-odds aggregation function $f_{\alpha,\gamma}$ of Definition 5.2 with $\alpha = 0.656089$ and $\gamma = 0.498268$, evaluated at the prior mean $\mu$ (identified from the marginal forecast distribution of expert 1 as its mean, by Bayes plausibility), has worst-case regret strictly below $0.0228$: $\mathrm{Reg}_{\Pi_{CI}}[f_{0.656089, 0.498268}] < 0.0228$, the supremum ranging over every state space $0 \le \theta_1 \le \theta_2 \le 1$, every prior and every conditionally independent information structure on arbitrary signal spaces.
--
--   Differences from the source:
--   - reading: "guarantees worst-case regret at most 0.0228; that is, Reg ≈ 0.022763 < 0.0228" → RegM … < 0.0228; reason: the displayed claim of the proposition is the strict bound < 0.0228; the approximate value 0.022763 is a numerical report, not a bound
--   - encoding: f_{α,γ} uses the prior mean µ, which the known-marginal aggregator identifies → the marginal-aware aggregator (P₁, P₂) ↦ f_{α,γ} with µ = ∫ x dP₁(x); reason: Bayes plausibility: the mean of expert 1's report law is E[θ] = µ; the rule uses nothing else of the instance
--   - encoding: f_{α,γ}(x₁, x₂) = 1/(1 + (µ/(1 − µ))^γ ((1 − x₁)/x₁)^α ((1 − x₂)/x₂)^α), undefined at reports 0, 1 or µ ∈ {0, 1} → extended log-odds convention: µ ≤ 0 ↦ 0, µ ≥ 1 ↦ 1; for µ ∈ (0,1) a report 0 ↦ 0, a report 1 ↦ 1, the conflicting pair ↦ 1/2; reason: the limits of the formula for α > 0 and 2α − γ > 0; µ ∈ {0,1} forces both reports to equal µ almost surely, and the conflicting pair has probability zero
--   - encoding: the aggregator knows each expert's marginal forecast distribution (and nothing else of Θ, λ, π) and may choose f depending on it → a marginal-aware aggregator g : Measure ℝ → Measure ℝ → (ℝ → ℝ → ℝ) whose every value is an aggregation function (IsMarginalAgg); on an instance it uses g(law of x₁, law of x₂); reason: a rule that may depend only on the two marginal report laws; this is exactly the information Section 5 grants
--   - encoding: state space Θ = {θ₁, θ₂} ⊂ [0,1] with θ₁ ≤ θ₂, prior λ, information structure π ∈ Δ(Θ × S₁ × S₂) on unspecified signal spaces → states indexed by Bool (false ↦ θ₁, true ↦ θ₂) with 0 ≤ θ₁ ≤ θ₂ ≤ 1, π a probability measure on Bool × S₁ × S₂ (prior = its Bool-marginal) over arbitrary measurable signal spaces S₁, S₂ in a universe u; reason: Lean convention; every source instance is one of these and conversely (θ₁ = θ₂ allowed in both)
--   - encoding: reports x_i(s_i) = Pr_π[ω = 1 | s_i] and benchmark f^Bayes(x(s)) = Pr_π[ω = 1 | s₁, s₂] → x_i = E_π[θ | s_i] and f^Bayes = E_π[θ | s₁, s₂], Mathlib conditional expectations with respect to σ(s_i) and σ(s₁, s₂); reason: given θ the outcome is Bern(θ), so Pr[ω = 1 | ·] = E[θ | ·] (the source uses this, eq. (11), p. 27); versions differ only on null sets, which changes no expectation
--   - encoding: L(f | Θ, π) = E_{(θ,s)∼π, ω∼Bern(θ)}[(f(x(s)) − ω)² − (f^Bayes(x(s)) − ω)²] → the inner expectation over ω ∼ Bern(θ) is written out as θ(y − 1)² + (1 − θ)y² and the outer one is the Bochner integral against π; reason: the expectation of a function of a Bernoulli variable; same value
--   - encoding: Reg_Π[f] = sup over Θ ⊂ [0,1]² and π ∈ Π of L(f | Θ, π) (and inf_f of it) → an EReal supremum over all instances (θ₁, θ₂, S₁, S₂, π) in the class (Reg / RegCI / RegBO / RegGen), and an EReal infimum over the subtype of aggregation functions; reason: EReal makes the supremum and infimum total; the indexing set is nonempty, so no junk value arises
-- source:
--   Zhi Chen, Cheng Peng and Wei Tang, Prior-Agnostic Robust Forecast Aggregation, arXiv:2604.24517v2, Proposition 5.3, p. 23

import Mathlib
import Definitions.hex_c1.hex_6c.Def_PriorAgnosticAgg_MarginalAgg
import Definitions.hex_d9.hex_e1.Def_PriorAgnosticAgg_fAlphaGamma

universe u

namespace PriorAgnosticAgg

open MeasureTheory

/-- Proposition 5.3, arXiv:2604.24517v2, p. 23: with known marginal forecast distributions, the
generalized log-odds aggregation function `f_{α,γ}` with `α = 0.656089`, `γ = 0.498268`, evaluated at the
prior mean `μ` identified from expert 1's marginal forecast distribution (`μ = ∫ x dP₁(x)`, Bayes
plausibility), has worst-case regret strictly below `0.0228` over all state spaces and all conditionally
independent information structures. -/
theorem proposition_5_3 :
    RegM.{u} (fun P₁ _ => fAlphaGamma 0.656089 0.498268 (∫ x, x ∂P₁)) Instance.IsCI
      < ((0.0228 : ℝ) : EReal) := by sorry

end PriorAgnosticAgg
