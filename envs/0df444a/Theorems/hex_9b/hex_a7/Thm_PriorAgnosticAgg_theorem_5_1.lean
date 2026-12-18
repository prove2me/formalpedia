-- Prove2me | Theorems.hex_9b.hex_a7.Thm_PriorAgnosticAgg_theorem_5_1
-- name    : PriorAgnosticAgg.theorem_5_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:33:44.382599+00:00
-- url     : https://prove2.me/theorems/9ba7fc0a-7a13-53a5-9fad-f02674ada4b2
-- title:
--   Theorem 5.1 — known marginals: lower bound (5√5 − 11)/8 over CI structures with unknown state space
-- statement:
--   Even when the aggregator knows each expert's marginal forecast distribution, every aggregation rule (one aggregation function $f : [0,1]^2 \to [0,1]$ chosen for each pair of marginal forecast distributions) has worst-case regret at least $(5\sqrt5 - 11)/8 \approx 0.022542$ over every state space $0 \le \theta_1 \le \theta_2 \le 1$, every prior and every conditionally independent information structure: $\inf_f \mathrm{Reg}_{\Pi_{CI}}[f] \ge (5\sqrt5-11)/8$.
--
--   Differences from the source:
--   - encoding: the aggregator knows each expert's marginal forecast distribution (and nothing else of Θ, λ, π) and may choose f depending on it → a marginal-aware aggregator g : Measure ℝ → Measure ℝ → (ℝ → ℝ → ℝ) whose every value is an aggregation function (IsMarginalAgg); on an instance it uses g(law of x₁, law of x₂); reason: a rule that may depend only on the two marginal report laws; this is exactly the information Section 5 grants
--   - encoding: state space Θ = {θ₁, θ₂} ⊂ [0,1] with θ₁ ≤ θ₂, prior λ, information structure π ∈ Δ(Θ × S₁ × S₂) on unspecified signal spaces → states indexed by Bool (false ↦ θ₁, true ↦ θ₂) with 0 ≤ θ₁ ≤ θ₂ ≤ 1, π a probability measure on Bool × S₁ × S₂ (prior = its Bool-marginal) over arbitrary measurable signal spaces S₁, S₂ in a universe u; reason: Lean convention; every source instance is one of these and conversely (θ₁ = θ₂ allowed in both)
--   - encoding: reports x_i(s_i) = Pr_π[ω = 1 | s_i] and benchmark f^Bayes(x(s)) = Pr_π[ω = 1 | s₁, s₂] → x_i = E_π[θ | s_i] and f^Bayes = E_π[θ | s₁, s₂], Mathlib conditional expectations with respect to σ(s_i) and σ(s₁, s₂); reason: given θ the outcome is Bern(θ), so Pr[ω = 1 | ·] = E[θ | ·] (the source uses this, eq. (11), p. 27); versions differ only on null sets, which changes no expectation
--   - encoding: L(f | Θ, π) = E_{(θ,s)∼π, ω∼Bern(θ)}[(f(x(s)) − ω)² − (f^Bayes(x(s)) − ω)²] → the inner expectation over ω ∼ Bern(θ) is written out as θ(y − 1)² + (1 − θ)y² and the outer one is the Bochner integral against π; reason: the expectation of a function of a Bernoulli variable; same value
--   - encoding: aggregation function f : [0,1]² → [0,1] → f : ℝ → ℝ → ℝ with f([0,1]²) ⊆ [0,1] (IsAggFn); values off [0,1]² are unconstrained; reason: reports lie in [0,1] almost surely, so values off the square never affect a regret; every source f extends to such a map
--   - encoding: Reg_Π[f] = sup over Θ ⊂ [0,1]² and π ∈ Π of L(f | Θ, π) (and inf_f of it) → an EReal supremum over all instances (θ₁, θ₂, S₁, S₂, π) in the class (Reg / RegCI / RegBO / RegGen), and an EReal infimum over the subtype of aggregation functions; reason: EReal makes the supremum and infimum total; the indexing set is nonempty, so no junk value arises
-- source:
--   Zhi Chen, Cheng Peng and Wei Tang, Prior-Agnostic Robust Forecast Aggregation, arXiv:2604.24517v2, Theorem 5.1, p. 20

import Mathlib
import Definitions.hex_c1.hex_6c.Def_PriorAgnosticAgg_MarginalAgg

universe u

namespace PriorAgnosticAgg

/-- Theorem 5.1, arXiv:2604.24517v2, p. 20: with knowledge of each expert's marginal forecast
distribution, for any aggregation rule (which may depend on the two marginal forecast distributions),
`inf_f Reg_{Π_CI}[f] ≥ (5√5 − 11)/8` over all state spaces and conditionally independent structures. -/
theorem theorem_5_1 :
    (((5 * Real.sqrt 5 - 11) / 8 : ℝ) : EReal)
      ≤ ⨅ g : {g : MarginalAgg // IsMarginalAgg g}, RegM.{u} g.1 Instance.IsCI := by sorry

end PriorAgnosticAgg
