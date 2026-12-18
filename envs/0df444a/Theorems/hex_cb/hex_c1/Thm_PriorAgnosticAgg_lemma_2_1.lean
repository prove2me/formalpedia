-- Prove2me | Theorems.hex_cb.hex_c1.Thm_PriorAgnosticAgg_lemma_2_1
-- name    : PriorAgnosticAgg.lemma_2_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:24:06.896425+00:00
-- url     : https://prove2.me/theorems/cbc10e04-dbd2-5d33-a83c-fa8f532e9585
-- title:
--   Lemma 2.1 — regret simplification: L(f | Θ, π) = E[(f(x(s)) − f^Bayes(x(s)))²]
-- statement:
--   For every state space $\Theta = \{\theta_1 \le \theta_2\} \subset [0,1]$, every information structure $\pi$ (arbitrary signal spaces, arbitrary dependence between the signals) and every Borel-measurable aggregation function $f : [0,1]^2 \to [0,1]$,
--   $$L(f \mid \Theta, \pi) = \mathbb E_{(\theta,s)\sim\pi}\big[(f(x_1(s_1), x_2(s_2)) - f^{\mathrm{Bayes}}(x(s)))^2\big].$$
--
--   Differences from the source:
--   - reading: any aggregation function f → any Borel-measurable aggregation function f (Measurable (uncurry f)); reason: on general signal spaces the source's expectation L(f | Θ, π) is defined only for measurable f; excluded cases: non-measurable f, for which the source statement has no meaning
--   - encoding: state space Θ = {θ₁, θ₂} ⊂ [0,1] with θ₁ ≤ θ₂, prior λ, information structure π ∈ Δ(Θ × S₁ × S₂) on unspecified signal spaces → states indexed by Bool (false ↦ θ₁, true ↦ θ₂) with 0 ≤ θ₁ ≤ θ₂ ≤ 1, π a probability measure on Bool × S₁ × S₂ (prior = its Bool-marginal) over arbitrary measurable signal spaces S₁, S₂ in a universe u; reason: Lean convention; every source instance is one of these and conversely (θ₁ = θ₂ allowed in both)
--   - encoding: reports x_i(s_i) = Pr_π[ω = 1 | s_i] and benchmark f^Bayes(x(s)) = Pr_π[ω = 1 | s₁, s₂] → x_i = E_π[θ | s_i] and f^Bayes = E_π[θ | s₁, s₂], Mathlib conditional expectations with respect to σ(s_i) and σ(s₁, s₂); reason: given θ the outcome is Bern(θ), so Pr[ω = 1 | ·] = E[θ | ·] (the source uses this, eq. (11), p. 27); versions differ only on null sets, which changes no expectation
--   - encoding: L(f | Θ, π) = E_{(θ,s)∼π, ω∼Bern(θ)}[(f(x(s)) − ω)² − (f^Bayes(x(s)) − ω)²] → the inner expectation over ω ∼ Bern(θ) is written out as θ(y − 1)² + (1 − θ)y² and the outer one is the Bochner integral against π; reason: the expectation of a function of a Bernoulli variable; same value
--   - encoding: aggregation function f : [0,1]² → [0,1] → f : ℝ → ℝ → ℝ with f([0,1]²) ⊆ [0,1] (IsAggFn); values off [0,1]² are unconstrained; reason: reports lie in [0,1] almost surely, so values off the square never affect a regret; every source f extends to such a map
-- source:
--   Zhi Chen, Cheng Peng and Wei Tang, Prior-Agnostic Robust Forecast Aggregation, arXiv:2604.24517v2, Lemma 2.1, p. 7 (restated and proved in Appendix A, p. 27)

import Mathlib
import Definitions.hex_cd.hex_d0.Def_PriorAgnosticAgg_Instance

universe u

namespace PriorAgnosticAgg

open MeasureTheory

/-- Lemma 2.1 (regret simplification), arXiv:2604.24517v2, p. 7 (proved in Appendix A, p. 27):
for every state space `Θ = {θ₁ ≤ θ₂} ⊂ [0,1]`, every information structure `π` (arbitrary signal spaces,
arbitrary correlation) and every aggregation function `f`,
`L(f | Θ, π) = E[(f(x(s)) − f^Bayes(x(s)))²]`.
Borel measurability of `f` is the condition under which the source's expectation is defined. -/
theorem lemma_2_1 (f : ℝ → ℝ → ℝ) (hf : IsAggFn f) (hfm : Measurable (Function.uncurry f))
    (I : Instance.{u}) :
    regret f I = ∫ p, (f (I.report₁ p) (I.report₂ p) - I.bayes p) ^ 2 ∂I.law := by sorry

end PriorAgnosticAgg
