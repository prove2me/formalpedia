-- Prove2me | Theorems.hex_a3.hex_35.Thm_PriorAgnosticAgg_proposition_3_5
-- name    : PriorAgnosticAgg.proposition_3_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:27:17.407837+00:00
-- url     : https://prove2.me/theorems/a3357c0f-bcff-518c-8257-6ff156c4cb52
-- title:
--   Proposition 3.5 — known state space {0,1}: f_0.5168 has worst-case regret at most 0.022599
-- statement:
--   In the setting where the state space is known to be $\Theta = \{0, 1\}$, the log-odds aggregation function $f_\alpha$ with $\alpha = 0.5168$ guarantees worst-case regret at most $0.022599$: the supremum of $L(f_{0.5168} \mid \{0,1\}, \pi)$ over every prior on $\{0,1\}$ and every conditionally independent information structure (arbitrary signal spaces) is at most $0.022599$.
--
--   Differences from the source:
--   - reading: "the aggregation function with f_α α = 0.5168" → f_α with α = 0.5168; reason: typesetting slip; the displayed Reg_{Π_CI}[f_{0.5168}] and the following text (Figure 2, α ≈ 0.5168) fix the intended reading
--   - encoding: f_α(x₁, x₂) = 1/(1 + ((1 − x₁)/x₁)^α ((1 − x₂)/x₂)^α), undefined at reports 0, 1 → extended log-odds convention: f = 0 when a report is 0, f = 1 when a report is 1 (α > 0), and 1/2 for the pair (0,1)/(1,0); reason: the limits of the formula (logit 0 = −∞, logit 1 = +∞); the conflicting pair has probability zero under every information structure, so its value changes no regret
--   - encoding: state space Θ = {θ₁, θ₂} ⊂ [0,1] with θ₁ ≤ θ₂, prior λ, information structure π ∈ Δ(Θ × S₁ × S₂) on unspecified signal spaces → states indexed by Bool (false ↦ θ₁, true ↦ θ₂) with 0 ≤ θ₁ ≤ θ₂ ≤ 1, π a probability measure on Bool × S₁ × S₂ (prior = its Bool-marginal) over arbitrary measurable signal spaces S₁, S₂ in a universe u; reason: Lean convention; every source instance is one of these and conversely (θ₁ = θ₂ allowed in both)
--   - encoding: reports x_i(s_i) = Pr_π[ω = 1 | s_i] and benchmark f^Bayes(x(s)) = Pr_π[ω = 1 | s₁, s₂] → x_i = E_π[θ | s_i] and f^Bayes = E_π[θ | s₁, s₂], Mathlib conditional expectations with respect to σ(s_i) and σ(s₁, s₂); reason: given θ the outcome is Bern(θ), so Pr[ω = 1 | ·] = E[θ | ·] (the source uses this, eq. (11), p. 27); versions differ only on null sets, which changes no expectation
--   - encoding: L(f | Θ, π) = E_{(θ,s)∼π, ω∼Bern(θ)}[(f(x(s)) − ω)² − (f^Bayes(x(s)) − ω)²] → the inner expectation over ω ∼ Bern(θ) is written out as θ(y − 1)² + (1 − θ)y² and the outer one is the Bochner integral against π; reason: the expectation of a function of a Bernoulli variable; same value
--   - encoding: Reg_Π[f] = sup over Θ ⊂ [0,1]² and π ∈ Π of L(f | Θ, π) (and inf_f of it) → an EReal supremum over all instances (θ₁, θ₂, S₁, S₂, π) in the class (Reg / RegCI / RegBO / RegGen), and an EReal infimum over the subtype of aggregation functions; reason: EReal makes the supremum and infimum total; the indexing set is nonempty, so no junk value arises
-- source:
--   Zhi Chen, Cheng Peng and Wei Tang, Prior-Agnostic Robust Forecast Aggregation, arXiv:2604.24517v2, Proposition 3.5, p. 15

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha

universe u

namespace PriorAgnosticAgg

/-- Proposition 3.5, arXiv:2604.24517v2, p. 15: in the known state space setting `Θ = {0, 1}`, the
log-odds aggregation function `f_α` with `α = 0.5168` guarantees worst-case regret at most `0.022599`;
the supremum ranges over all priors and all conditionally independent information structures on
`Θ = {0, 1}`. -/
theorem proposition_3_5 :
    Reg.{u} (fAlpha 0.5168) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) ≤ ((0.022599 : ℝ) : EReal) := by sorry

end PriorAgnosticAgg
