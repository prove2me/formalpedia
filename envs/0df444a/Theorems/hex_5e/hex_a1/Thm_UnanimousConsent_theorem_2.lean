-- Prove2me | Theorems.hex_5e.hex_a1.Thm_UnanimousConsent_theorem_2
-- name    : UnanimousConsent.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:53:13.21183+00:00
-- url     : https://prove2.me/theorems/5ea192d3-c8c7-53e1-89ba-d2d7c752ab9a
-- title:
--   Theorem 2 — an optimal test exists and is the deterministic binary test of a solution Θ*₁ of Problem (P*)
-- statement:
--   **Theorem 2** (Existence and characterization). There exists an optimal test, represented by a set of states $\Theta_1^*\subseteq\Theta$: it generates the proposal signal if $\theta\in\Theta_1^*$ and the null signal if $\theta\in\Theta_0^*=\Theta\setminus\Theta_1^*$, where $\Theta_1^*$ solves
--
--   Problem (P\*): $\max_{\Theta_1\subseteq\Theta}\int_{\Theta_1}u\,dG\cdot\Pr[\int_{\Theta_1}v(\theta,\lambda)\,dG(\theta)\ge0]$ s.t. $\int_{\Theta\setminus\Theta_1}u\,dG\le0$ if $\Theta_1\ne\emptyset$ (IC-P').
--
--   Formally: (i) Problem (P\*) has a solution; (ii) for every solution $\Theta_1^*$, the deterministic binary test $t_{\Theta_1^*}$ with some proposal set $P\subseteq\{G(\cdot\mid\Theta_1^*)\}$ is an optimal outcome of Problem (P) — trustworthy and at least as good as every trustworthy outcome — and its value is $J(\Theta_1^*)$.
--
--   Differences from the source:
--   - encoding: Θ = [−1, 1], G continuous with pdf g, u and v bounded with inf u < 0 < sup u and inf_θ v(θ, λ) < 0 < sup_θ v(θ, λ) → Env.Standing: G a probability measure on ℝ with G(ℝ ∖ Θ) = 0 and G ≪ Lebesgue; u bounded on Θ, v bounded on Θ × Λ, both measurable; some state with u < 0 and some with u > 0 (same for v(·, λ), λ ∈ Λ); reason: the same instances: for bounded functions the inf/sup sign conditions are the existence of such states; measurability is implicit in the paper
--   - reading: a test is (S, σ) with S compact and σ : Θ → Δ(S) measurable, used interchangeably with its posterior distribution (p. 7) → a Bayes-plausible probability measure τ on posteriors (Borel probability measures on ℝ); realizable signals are the support of τ, and (IC-P) is imposed on all pairs of them; reason: the paper uses the posterior formulation interchangeably (p. 7); Definition 1 quantifies over all signals of S
--   - generalization: optimality among trustworthy tests whose principal proposes iff E_ψ[u] ≥ 0 → optimality against every trustworthy outcome (τ, P) with any Borel proposal set P; reason: the comparison class contains the source's (P = {m_u ≥ 0}), so the claim specializes to it
--   - reading: the optimal test proposes after the proposal signal (principal-preferred selection, p. 9) → some proposal set P ⊆ {G(· | Θ*₁)} works (P = ∅ when J(Θ*₁) = 0); reason: footnote 21: a proposal with negative expected payoff is never made; with P fixed to {m_u ≥ 0} the weak (IC-P′) would not match a null signal with m_u = 0
--   - reading: Θ₁ ⊆ Θ, Pr[·] over λ (footnote 20) → Θ₁ measurable; Pr is the F-measure of the accepting types in Λ; reason: the proof (p. 29) derives measurability from σ; F(Λ) = 1
--   - generalization: there exists an optimal test represented by a set Θ*₁ solving (P*) → existence of a solution, and every solution of (P*) represents an optimal test; reason: a solution has J ≥ J(∅) = 0 and (IC-P′) makes the null posterior's u-mean ≤ 0, so the representation holds for each solution; it implies the existential claim
--   - encoding: Θ/Θ₁ → Θ \ Θ₁ (set difference); reason: notation
-- source:
--   Li and Xu, Learning and Communication Towards Unanimous Consent, arXiv:2405.18521v3, Theorem 2, p. 12 (PDF 13)

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model
import Definitions.hex_9d.hex_89.Def_UnanimousConsent_Tests
import Definitions.hex_5d.hex_ec.Def_UnanimousConsent_Outcomes
import Definitions.hex_75.hex_27.Def_UnanimousConsent_PStar

open MeasureTheory Set

namespace UnanimousConsent

/-- **Theorem 2** (Existence and characterization; arXiv:2405.18521v3, p. 12). There exists an
optimal test, represented by a set of states `Θ₁* ⊆ Θ`: the deterministic binary test that sends
the proposal signal on `Θ₁*` and the null signal on `Θ₀* = Θ \ Θ₁*`, where `Θ₁*` solves
Problem (P*).

In Lean: (i) Problem (P*) has a solution; (ii) for every solution `Θ₁*`, the deterministic
binary test `t_{Θ₁*}`, with a proposal set contained in its proposal posterior, is an optimal
outcome of Problem (P) (trustworthy, and at least as good as every trustworthy outcome), with
value `J(Θ₁*)`. -/
theorem theorem_2 (E : Env) (hE : E.Standing) :
    (∃ Θ₁, E.SolvesPStar Θ₁) ∧
      ∀ Θ₁, E.SolvesPStar Θ₁ → ∃ P ⊆ ({condPost E.G Θ₁} : Set Posterior),
        E.IsOptimalOutcome (detTest E.G Θ₁) P ∧ E.value (detTest E.G Θ₁) P = E.J Θ₁ := by sorry

end UnanimousConsent
