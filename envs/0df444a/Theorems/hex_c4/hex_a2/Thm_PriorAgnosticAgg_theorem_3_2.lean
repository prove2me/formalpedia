-- Prove2me | Theorems.hex_c4.hex_a2.Thm_PriorAgnosticAgg_theorem_3_2
-- name    : PriorAgnosticAgg.theorem_3_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:27:17.402294+00:00
-- url     : https://prove2.me/theorems/c4a2b6f0-af5f-5936-a0fa-d5c2202b3fe9
-- title:
--   Theorem 3.2 — the log-odds aggregator f_0.585 has worst-case regret at most 0.025512 over CI structures
-- statement:
--   With $\alpha = 0.585$, the log-odds aggregation function $f_\alpha$ of Definition 3.1 guarantees worst-case regret at most $0.025512$: $\mathrm{Reg}_{\Pi_{CI}}[f_{0.585}] \le 0.025512$, where the supremum ranges over every state space $0 \le \theta_1 \le \theta_2 \le 1$, every prior, and every conditionally independent information structure on arbitrary signal spaces.
--
--   Differences from the source:
--   - encoding: f_α(x₁, x₂) = 1/(1 + ((1 − x₁)/x₁)^α ((1 − x₂)/x₂)^α), undefined at reports 0, 1 → extended log-odds convention: f = 0 when a report is 0, f = 1 when a report is 1 (α > 0), and 1/2 for the pair (0,1)/(1,0); reason: the limits of the formula (logit 0 = −∞, logit 1 = +∞); the conflicting pair has probability zero under every information structure, so its value changes no regret
--   - encoding: state space Θ = {θ₁, θ₂} ⊂ [0,1] with θ₁ ≤ θ₂, prior λ, information structure π ∈ Δ(Θ × S₁ × S₂) on unspecified signal spaces → states indexed by Bool (false ↦ θ₁, true ↦ θ₂) with 0 ≤ θ₁ ≤ θ₂ ≤ 1, π a probability measure on Bool × S₁ × S₂ (prior = its Bool-marginal) over arbitrary measurable signal spaces S₁, S₂ in a universe u; reason: Lean convention; every source instance is one of these and conversely (θ₁ = θ₂ allowed in both)
--   - encoding: reports x_i(s_i) = Pr_π[ω = 1 | s_i] and benchmark f^Bayes(x(s)) = Pr_π[ω = 1 | s₁, s₂] → x_i = E_π[θ | s_i] and f^Bayes = E_π[θ | s₁, s₂], Mathlib conditional expectations with respect to σ(s_i) and σ(s₁, s₂); reason: given θ the outcome is Bern(θ), so Pr[ω = 1 | ·] = E[θ | ·] (the source uses this, eq. (11), p. 27); versions differ only on null sets, which changes no expectation
--   - encoding: L(f | Θ, π) = E_{(θ,s)∼π, ω∼Bern(θ)}[(f(x(s)) − ω)² − (f^Bayes(x(s)) − ω)²] → the inner expectation over ω ∼ Bern(θ) is written out as θ(y − 1)² + (1 − θ)y² and the outer one is the Bochner integral against π; reason: the expectation of a function of a Bernoulli variable; same value
--   - encoding: Reg_Π[f] = sup over Θ ⊂ [0,1]² and π ∈ Π of L(f | Θ, π) (and inf_f of it) → an EReal supremum over all instances (θ₁, θ₂, S₁, S₂, π) in the class (Reg / RegCI / RegBO / RegGen), and an EReal infimum over the subtype of aggregation functions; reason: EReal makes the supremum and infimum total; the indexing set is nonempty, so no junk value arises
-- source:
--   Zhi Chen, Cheng Peng and Wei Tang, Prior-Agnostic Robust Forecast Aggregation, arXiv:2604.24517v2, Theorem 3.2, p. 10

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha

universe u

namespace PriorAgnosticAgg

/-- Theorem 3.2, arXiv:2604.24517v2, p. 10: with `α = 0.585`, the log-odds aggregation function `f_α`
guarantees worst-case regret at most `0.025512` over all state spaces `Θ = {θ₁ ≤ θ₂} ⊂ [0,1]`, all
priors and all conditionally independent information structures: `Reg_{Π_CI}[f_{0.585}] ≤ 0.025512`. -/
theorem theorem_3_2 : RegCI.{u} (fAlpha 0.585) ≤ ((0.025512 : ℝ) : EReal) := by sorry

end PriorAgnosticAgg
